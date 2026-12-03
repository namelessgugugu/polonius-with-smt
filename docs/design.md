# 核心设计详解：前向符号状态 Γ 借用检查器

本文系统介绍 `state_analysis/` 的抽象状态表示、借用生命周期规则、分支合流、循环头不动点以及已知语义边界。

---

## 1. 设计出发点：为什么用“前向状态 + 延迟报错”？

Polonius Naive 的核心机制是**在访问点立即报错**：它先用反向数据流算出每个引用 origin 在哪些点还活跃（liveness），再结合前向推导的 `origin_contains_loan_at`，一旦在访问点发现某个活跃 origin 包含被撤销的 loan，就在访问点报告冲突。

这种方法天然与路径条件、算术值和数组下标解耦。本项目反过来采用**纯前向符号状态 + 延迟报错**的范式：

- **访问所有者/父引用时并不立刻报错**，而是把所有依赖被撤销 loan 的子引用叶子标记为 `Empty(cause=L)`（记录导致失效的 loan 编号作为诊断证据）；
- **只有当后续程序在某条可达路径上真正使用一个可能已失效的引用时，才报告借用错误**；
- 因为不需要反向 liveness，借用权限、整数值、数组下标和分支路径条件可以统一保存在同一个符号状态 $\Gamma$ 中，由 Z3 一次性协同推理。

**精度保证（不减弱 Polonius 的能力）**：去掉反向 liveness 并不会牺牲 Polonius 原有的接受能力。即使退化到不使用值精化、数组下标与 `len` 的纯前向核心片段（`int`、嵌套 `pair`、可变引用与整值签名），任何被 Polonius Naive 接受的程序也同样会被前向 $\Gamma$ 分析接受，即 $\operatorname{Accept}(N) \subseteq \operatorname{Accept}(F)$。这一相对精度结论的非形式化论证见 [纯前向 Γ 借用分析相对于 Polonius Naive 的精度](forward_naive_proof.md)（通过追溯“延迟报错点 $\to$ 触发失效的访问点”与 Naive 反向活跃性及 R1–R9 规则建立对应关系）。

---

## 2. 状态 Γ 与类型导向的 SMT 权限树

在每个可达的 CFG 程序点，符号状态是一个二元组 `Gamma(slots, phi)`（定义于 [smt_context.py](../state_analysis/smt_context.py)）：

- **`slots`**：从每个绑定 ID 与实参临时槽到 Z3 项的映射；
- **`phi`**：所有槽共享的路径约束布尔公式（由入口前提、分支守卫、函数后件、数组界内条件等累积）。

每个槽的 Z3 Datatype 由数据的**类型结构**递归决定（实现于 [logical_tree.py](../state_analysis/logical_tree.py)）：

```text
Slot(int)       = Empty(cause) | Ready(value, W) | Lent(J, W)
Slot(pair<A,B>) = Empty(cause) | Pair(Slot(A), Slot(B))
Slot(array<A>)  = Empty(cause) | Arr(length, header: Slot(int), elems: Array(Int, Slot(A)))
```

### 关键设计要点

1. **叶子上的两个集合 $J$ 与 $W$**：
   - **$J$（`borrowers`）** 是静态 loan 编号的 SMT 集合，记录在处于 `Lent` 状态的父叶子上，表示**直接借走该叶子的 loan**。在任一单次具体执行中，独占借出的叶子恰有一个直接借用者（$|J| = 1$）。
   - **$W$（`watches` / `saved`）** 也是静态 loan 编号的 SMT 集合，记录在引用叶子上（无论是 `Ready` 还是暂时再借出后的 `Lent`），表示**该引用依赖的所有 loan（含祖先与本次借用）**。所有者的 $W$ 恒为空集 $\emptyset$。
2. **`Empty(cause)` 的诊断字段**：
   - `cause == 0` 表示该槽因移动或未交付而为空（报错类型为 `move`）；
   - `cause == k > 0` 表示该引用叶子因 loan `k` 被撤销而失效（报错类型为 `borrow`，并指向对应的 loan 名称）。
3. **数组按类型深度编码，而非按数组长度展开**：
   - `Slot(array<A>)` 使用 SMT 理论数组 `Array(Int, Slot(A))` 表示元素槽，通过 `select` 读取、`store` 更新，并单独携带逻辑长度 `length` 与独立的**数组头叶子 `header: Slot(int)`**。
   - 因此，**SMT sort 的数量只取决于类型嵌套深度，与数组长度无关**（测试中长度 `100_000` 的嵌套数组与长度 `4` 的数组使用完全相同的 SMT sort）。
   - 独立 `header` 叶子使得零长数组也可以被借出、失效和检验返回来源；经引用导航访问元素只需容器非空，而经引用显式求 `len(*r)` 还必须持有或能收回 `header` 权限。

---

## 3. 借用生命周期与单点转移规则

`Transfer`（[transfer.py](../state_analysis/transfer.py)）对每个程序点按序执行降级后的原子指令，核心围绕四个机制协作：

```mermaid
stateDiagram-v2
    [*] --> Ready : 初始化 / 入口交付
    Ready --> Lent : 签发 loan L (lend)<br/>父叶写入 J={L}, 子叶获得 W父∪{L}
    Lent --> Ready : 访问父节点收回 (reclaim)<br/>或无存活引用再持有 J (release)<br/>整数恢复为新未知值
    Ready --> Empty : 按值移动 (cause=0)<br/>或祖先被访问命中 W (cause=L)
    Lent --> Empty : 祖先被访问命中 saved W (cause=L)<br/>或整槽移动
    Empty --> Ready : 可变所有者整块回填 (write)
```

### 3.1 签发借用（`lend`）

对 `&mut place` 或 `reborrow(place, need)` 签发静态编号 `L`：
1. 若涉及数组下标 `&mut a[i]`，先在当前状态求值下标 `i`（下标越界则终止该条执行路径，等价于在 `phi` 中加入界内约束）；之后修改变量 `i`，已写入槽中的借用保持原位。
2. 对选中的父叶调用 `touch`，撤销先前冲突的子借用；随后将选中的父叶更新为 `Lent({L}, W父)`。
3. 新建的子引用叶子获得依赖集合 `W父 ∪ {L}`（父为所有者时 `W父 = ∅`，子引用仅持有 `{L}`）。

### 3.2 访问失效（`touch` & `invalidate`）

每当读、写、移动或再借用某个位置时：
1. 收集被访问（且在权限掩码内）所有叶子上的直接借用者集合 $J$；
2. 扫描当前 $\Gamma$ 中**全部引用槽（含实参临时槽）**：任何引用叶子的 $W$ 与命中的 $J$ 相交，该叶子就在命中条件下变为 `Empty(cause=k)`。

### 3.3 权限回收（`reclaim` & `release`）

- **主动回收（`reclaim`）**：访问父节点后，被访问位置的 `Lent(J, W父)` 恢复为 `Ready(新未知值, W父)`。由于借用期间子引用可能修改过内存，恢复后的整数值是一个新鲜的未知符号（不保留借出前的旧值）。
- **自动释放（`release`）**：单点指令执行后，若某父叶的 $J$ 与当前 $\Gamma$ 中所有存活引用叶子的 $W$ 均无交集，自动将该 `Lent(J, W父)` 恢复为 `Ready(新未知值, W父)`。

### 3.4 死 loan 清理（`kill_unborrowed`）

在转移结果流出当前程序点、参与合流之前，检查每个普通 loan `L`：如果 $\Gamma$ 能证明其签发绑定的整棵树上**所有叶子的 $J$ 都不可能再包含 `L`**，就从所有引用叶子（含临时槽与 `Lent` 中保存的 `W`）删去 `L`。

- **直观示例**：设 `r = &mut x`（签发 `L0`）、`s = &mut *r`（签发 `L1`，故 `s` 携带 `W = {L0, L1}`）。随后执行 `r = &mut y` 重绑 `r`：旧 `*r` 上的 `J = {L1}` 消失，清理规则把 `s` 的 `W` 从 `{L0, L1}` 缩减为 `{L0}`。从此修改 `y` 不会影响 `s`，而修改 `x` 仍会通过 `L0` 正确撤销 `s`。
- **输入编号常驻**：函数入口为每个 `&'a mut` 参数分配的输入编号 `I_<param>` 没有本地签发绑定，因此永远不会被清理，专门用于在 `return` 处验证返回引用是否确实源自允许的输入生命周期。

### 3.5 分步对照示例：`return-left` vs `return-left-narrow`

假设 `extern first: for<'a> fn(r: &'a mut pair<int, int> ~ Pair(Ready(), Empty)) -> &'a mut int;`：

| 最初对 `p` 的借用写法 | `p.0` 与 `p.1` 的状态 | `s = first(r)` 携带的 `W` | 随后执行 `p.1 = 7; *s = 3;` |
|---|---|---|---|
| `r = &mut p`（`return-left`） | `p.0` 与 `p.1` 均为 `Lent({L0}, ∅)`，左右字段共享同一编号 `L0` | `{L0}` | **拒绝**：写 `p.1` 命中 `L0`，使 `s` 失效 |
| `r = reborrow(p, Pair(Ready(), Empty))`（`return-left-narrow`） | 仅 `p.0` 为 `Lent({L0}, ∅)`，`p.1` 保持 `Ready` | `{L0}` | **通过**：写 `p.1` 不命中 `L0`，`s` 保持有效 |

### 3.6 移动与可变所有者回填

- **仿射移动**：移动绑定会清空整个源槽（部分聚合也可整体移动）。函数调用先从左到右把全部实参 `Take` 到临时槽，到调用点再统一检查权限需求与 `requires`。因此 `f(a, a)` 必然在第二个实参处失败，即使两个形参需求互不相交。
- **整块回填**：可变所有者（`let mut`）可以用同类型新值整块回填任意缺失子树，前提是所有严格祖先容器都非空（例如 `p.0` 整块为空时可写 `p.0 = replacement`，但不能直接写 `p.0.1`）。通过可变引用覆盖则要求目标上已有完整权限。

---

## 4. 分支合流与循环不动点

这部分由 [solver.py](../state_analysis/solver.py)（`Engine`）与 [loop_hints.py](../state_analysis/loop_hints.py) 协同实现。

### 4.1 共享前驱选择器的守卫合流（`merge`）

对于非循环头的汇合点，传统静态分析往往对每个变量/字段独立取并，导致丢失跨变量关联。`Engine.merge` 为每次合流引入**同一个新鲜布尔变量 `choice`**：

```text
slots'[k] = ite(choice, slots_1[k], slots_2[k])   （对所有绑定 k 共享同一个 choice）
phi'      = ite(choice, phi_1,      phi_2)
```

- 假设两条分支分别用 `L1`、`L2` 将 `x` 借给 `r`，合流后 `J_x` 与 `W_r` 分别为 `ite(choice, {L1}, {L2})` 与 `ite(choice, {L1}, {L2})`——Z3 仍然能证明 `J_x == W_r`；
- 在 `branch` 示例中，`r` 的指向与 `b != 0` 绑定在同一个 `choice` 下，从而在第二个 `if b != 0` 中自动排除不可能的冲突组合。
- 对分支守卫边，若 Z3 能证明 `phi ∧ guard` 不可满足（`UNSAT`），则剪去该不可达边并记录到 `result.excluded`。

### 4.2 循环头：有限谓词抽象与归纳过滤（`loop_entry`）

为了保证循环在有限步内收敛，循环头不使用无限增长的 `ite` 嵌套，而是采用**基于模板的归纳谓词抽象（Predicate Abstraction）**：

1. **引入稳定槽符号**：为循环头可见的每个绑定分配一个新鲜 SMT 常量 `sym`，并附带固定的**良构域约束（`domain`）**：
   - 每个引用叶的 $W$ 只包含本程序内的合法 loan ID；
   - 每个处于 `Lent` 状态的叶子，其直接借用者集合 $J$ 必为某个合法单元素集 $\{L\}$（即独占借用形状约束 `Lent(f) ⇒ |J_f| = 1`）。
2. **构建有限候选谓词词汇（`templates`）**：
   - 存在性 / 空槽诊断归因（`is_empty`、`cause != k`）；
   - 权限与借用成员关系：对每个叶子 `f` 与相关借用 `L`，分别包含 `¬lent_by(f, L)`、`is_lent(f) ⇒ L ∈ J_f`、`L ∉ W_f`、`present(f) ⇒ L ∈ W_f` 及底层来源存在性；
   - 数组长度与全称量化元素谓词（`∀h ∈ [0, len). ...`）；
   - **整数阈值与关系守卫（[loop_hints.py](../state_analysis/loop_hints.py)）**：通过绑定级前后向依赖切片，只收集“可能流向循环头”与“循环头之后被使用”的整数常量（默认含 `0`）以及循环头可见变量之间的守卫比较，避免无关绑定膨胀候选集（见 [test_loop_hints.py](../tests/test_loop_hints.py)）。
3. **迭代剔除直至不动点**：每当初始入口或回边到达循环头，保留当前仍能被该边证明成立的候选谓词，丢弃无法证明的候选；一旦保留集合不再缩小即达到不动点。

### 4.3 可选显式循环不变量

对于涉及游标区间划分等复杂归纳性质的循环（例如每次迭代消费 `a[p]` 并把游标推进到 `p + 1`），可以在 `While` 上附加 `LoopInvariant(slots, conditions)`。求解器在初始入口和每条回边上检验不变量是否成立，并在循环体入口将其并入 `phi`（示例见 [test_refined_contracts.py](../tests/test_refined_contracts.py)）。

---

## 5. 结果查询接口与诊断归因

调用 `state_analysis.analyze(program)` 后，可在返回的 `StateAnalysis`（[results.py](../state_analysis/results.py)）上按源码位置只读查询求解完成的 $\Gamma$（底层经由 `StateQueries` 复用主求解器与证明缓存）：

- `result.accepted`：程序是否通过检查（等价于 `not result.diagnostics`）；
- `result.point_at(site, phase)`：按源码坐标定位 CFG 程序点 ID（如 `("body[3]", "write")`）；
- `result.slot_at(point, name)`：返回 `SlotView`，可链式调用 `.field_at((0, 1))`（嵌套字段）、`.index_at(2)`（界内下标）与 `.header`（数组头）查看任意子树（例如 `.index_at(2).field_at((0,))`）：
  - `.status`：返回 `"empty"`、`"partial"`、`"ready"` 或 `"dagger"`（对应 SMT 的 `Lent` 状态，格式化为 `†int`）；
  - `.blocked_by`：返回所有可能出现在 $J$ 中的直接借用者；
  - `.loans`：返回所有可能出现在 $W$ 中的依赖 loan；
  - `.roots`：由可能出现在 $W$ 中的 loan 追溯底层存储来源（局部绑定或输入生命周期）；
- `result.loans_at(point, name)`：等价于 `result.slot_at(point, name).loans` 的便捷查询；
- `result.proves_at(point, compare_expr)`：查询该程序点的 $\Gamma$ 能否证明给定的整数比较（遵循与源程序一致的解引用与投影规则，例如需用 `Deref(r)` 读取引用指向的整数；类型错误会抛出 `ProgramError`）；
- `result.diagnostics`：按程序点排序的诊断列表，区分 `move`、`borrow`、`lifetime`、`contract`、`invariant` 五类错误。

### 调试循环头候选谓词

由于 `StateAnalysis` 不再持有 `Engine` 实例，调试时若需观察某个循环头生成了多少候选谓词、不动点后保留了多少，可以直接实例化 `Engine` 并运行：

```python
from demo import loop
from state_analysis import Engine

engine = Engine(loop(safe=True), 1500)
result = engine.run()
head = result.point_at("body[4]", "condition")
print(len(engine.candidates[head][1]), len(engine.loops[head]))
```

---

## 6. 已知保守性与语义边界

1. **单笔借用覆盖多位置与循环重用编号**：
   - 一次借用若覆盖多个叶子（如 `r = &mut p`），这些叶子共享同一静态 loan 编号 `L`，收回任一叶子都会撤销整笔 loan（如前述 `return-left`）。
   - 循环体中同一语法借用点在多轮迭代中重用同一静态编号 `L`：若前后两轮分别借出的不同数组元素同时存活并带有 `L`，收回其中一个元素会使两版引用一起失效（这是静态编号有限化带来的保守性，不会放行不安全程序；重签发 `L` 只初始化新引用，不会复活旧空槽）。
2. **Z3 超时的保守处理**：
   - 主求解器默认单次查询超时 `1500ms`，轻量候选/清理求解器上限 `100ms`。一旦返回 `unknown`，候选过滤会保守丢弃该谓词，证明义务会保守报错，避免不健全放行。
3. **零权限引用返回的已知边界**：
   - 对于签名 `fn main<'a>(p: &'a mut int ~ Empty) -> &'a mut int ~ Empty`：
     - `return p;` 会报 `move of empty p`（入口按 `Empty` 交付后 `p` 的槽本身为空）；
     - `let mut x = 0; return &mut x;` 目前会通过（返回检查先将返回值削弱到结果视图 `Empty`，视图中没有任何可用叶子时，逐叶检查无法识别局部存储；不交付数组头的空前缀数组返回也会遇到类似情况）。
   - 若将零权限引用视为“可传递但不可解引用的指针句柄”，还需额外约定其移动语义与返回时的存储存活条件，该语义决策目前有意保留未定。
