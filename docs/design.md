# Design

本文介绍 `state_analysis/` 的整体设计路线，包括抽象状态表示、借用生命周期规则、分支合流、循环头不动点和已知边界。

---

## Preliminary

Rust 使用的是 Affine 的类型系统，即一个（非 Copy）值至多被使用一次（所有权机制），其借用系统允许短暂借出所有权，但借出后、返还前不能随意使用原值。大体上讲，即不能出现 借出 -> 修改原值 -> 再使用借出值 这样的 trace。

[[Polonius]](#references) 算法是一种检查借用规则是否被满足的分析算法，它使用反向 liveness 分析和正向（类）指针分析。先使用反向 liveness 分析标注程序点上每个引用是否还 live。再对每次借出标注 loan（类似于指针分析中的一个地址），再分析每个引用可能指向的 loan，在 loan 失效处判断是否还有相应（可能指向该 loan）的引用 live。

事实上，反向 liveness 不是必要的。[[Wu26]](#references) 提出，在 loan 返还处 invalidate 所有可能指向该 loan 的引用，并在后续使用这些引用时报错的纯前向分析仍能实现类似的效果，仅会导致报错位置变化。

---

## Overview

本项目以“让借用安全性依赖数值与条件关系的程序也能通过检查”为出发点，在纯前向借用分析 [[Wu26]](#references) 的基础上将借用权限与数值/路径推理统一到同一个 SMT 框架中，并围绕这一目标协同引入路径敏感性、细粒度数组部分借用与过程间部分所有权。具体包括四个核心部分：

1. **语言规约扩展**：在仿射核心语言上引入权限视图 `~ view`、显式部分再借用 `reborrow(place, view)`、函数契约与可选循环不变量，使用户能够表达细粒度部分所有权与数值依赖；
2. **符号状态与权限树**：在 CFG 的每个程序点前向维护符号状态 $\Gamma = (\text{slots}, \phi)$，以类型导向的递归 SMT 权限树统一编码所有权、借用集合 $J/W$、可变借用的最终值预言以及路径/数值约束；
3. **借用生命周期与单点转移**：在延迟报错的纯前向语义下定义借用签发、访问失效、最终值归还与权限回收以及死 loan 清理规则，并在单点转移中检查调用与返回义务；
4. **控制流合流与循环不动点**：分支汇合处用共享选择器 `ite(choice, ...)` 保留跨变量关联，循环头用有限候选谓词的归纳过滤保证收敛。

理论上，即便退化到不使用数值精化与数组下标的核心片段，我们也在 [Proof](forward_naive_proof.md) 中非形式化论证了本方法不弱于 Polonius Naive，即 $\operatorname{Accept}(N) \subseteq \operatorname{Accept}(F)$。

---

## Language Extensions

传统 Rust 风格的类型签名以整个对象为粒度，既无法声明“只借出结构体或数组的某一部分”，也无法表达下标之间的数值关系。为此，我们在核心语言上增加了三项轻量规约扩展：

1. **签名权限视图（`~ view`）**（[[Pak26]](#references)）：在函数参数与返回值类型后附加递归权限视图 `Node`（如仅持有 `.0` 的 `pair`，仅持有 `1` index 的 array），刻画过程间实际交付的子树权限并绑定契约逻辑变量，并进一步扩展到依赖整数值的数组元素与区间视图。
2. **显式部分再借用（`reborrow(place, view)`）**：在传统的整块可变借用 `&mut place` 之外，允许通过第二个参数 `view` 显式指定要借出的子权限；父位置仅将选中子树标记为借出，其余字段或数组元素仍保留可用权限。
3. **函数契约与可选循环不变量**：在 `main` 与 `extern` 签名上支持 `requires` / `ensures`（含 `forall` 区间量词），并在 `while` 上支持可选的 `invariant(...) where ...`，将过程间与复杂循环的数值和权限条件直接纳入 Z3 求解。

> 完整语法与动态语义见 [Language and Contracts](language-and-contracts.md)

---

## Symbolic State and Permission Trees

每个程序点上的符号状态为一个 pair $\Gamma = (\text{slots}, \phi)$：

- $\text{slots}$：从每个变量或临时值到权限树的映射，表示其持有的所有权；
- $\phi$：共享的路径约束布尔公式（由入口前提、分支守卫、函数后件、数组界内条件以及预言归还等式累积）。

权限树的形状由数据的类型递归决定：

```text
Slot(int)       = Empty(cause) | Ready(value, W, p) | Lent(J, W, p, q)
Slot(pair<A,B>) = Empty(cause) | Pair(Slot(A), Slot(B))
Slot(array<A>)  = Empty(cause) | Arr(length, header: Slot(int), elems: Array(Int, Slot(A)))
```

### 关键设计要点

1. **叶子上的两个集合 $J$ 与 $W$**：
   - **$J$（`borrowers`）** 是静态 loan 编号的 SMT 集合，记录在处于 `Lent` 状态的父叶子上，表示**直接借走该叶子的 loan**。在任一单次具体执行中，独占借出的叶子恰有一个直接借用者（$|J| = 1$）。
   - **$W$（`watches` / `saved`）** 也是静态 loan 编号的 SMT 集合，记录在引用叶子上（无论是 `Ready` 还是暂时再借出后的 `Lent`），表示**该引用依赖的所有 loan（含祖先与本次借用）**。所有者的 $W$ 恒为空集 $\emptyset$。
2. **叶子上的预言变量 $p$ 与 $q$（prophecy variable）**：
   - 借鉴 [[RustHorn]](#references) 与 [[Creusot]](#references) 对可变借用“当前值”与“最终值”的区分，引用叶子在 `Ready(value, W, p)` 中同时记录当前值 `value` 与结束时归还给借出方的最终值预言 $p$；
   - 再次借出时，父叶在 `Lent(J, W, p, q)` 中保留自身的归还义务 $p$，并引入新鲜预言 $q$ 表示子引用将归还的值；所有者没有上一层借出方，其 $p$ 仅作占位；
   - 两者均属于检查器内部的逻辑变量，程序不能直接读取它们。
3. **`Empty(cause)` 的诊断字段**：
   - `cause == 0` 表示该槽因移动或未交付而为空（报错类型为 `move`）；
   - `cause == k > 0` 表示该引用叶子因 loan `k` 被撤销而失效（报错类型为 `borrow`，并指向对应的 loan 名称）。
4. **数组按类型深度编码，与数组长度无关**：
   - `Slot(array<A>)` 使用 SMT 理论数组 `Array(Int, Slot(A))` 表示元素槽，通过 `select` 读取、`store` 更新，并单独携带逻辑长度 `length` 与独立的**数组头 `header: Slot(int)`**。
   - 因此，**SMT sort 的数量只取决于类型嵌套深度，与数组长度无关**。
   - 独立 `header` 叶子使得零长数组也可以被借出、失效和检验返回来源；经引用导航访问元素只需容器非空，而经引用显式求 `len(*r)` 还必须持有或能收回 `header` 权限。

---

## Borrow Lifecycle and Transfer Rules

符号执行原子指令的过程中，单个权限叶子的状态转换如下：

![权限叶子状态转移图](assets/borrow-lifecycle.svg)

### 签发借用（`lend`）

对 `&mut place` 或 `reborrow(place, need)` 签发静态编号 `L`：

1. 若涉及数组下标 `&mut a[i]`，先在当前状态求值下标 `i`（下标越界则终止该条执行路径，等价于在 `phi` 中加入界内约束）；之后修改变量 `i`，已写入槽中的借用保持原位；
2. 先按权限视图选出需要的叶子，再通过 `touch` 撤销冲突引用并确定可收回的值，随后证明所选视图可用（例如 `Pair(Ready(k), At(k, Ready()))` 左侧收回的最终值可以决定右侧下标是否有效）；
3. 对每个选中的 `Ready(v, W, p)` 分配新鲜预言 $q$：父叶更新为 `Lent({L}, W, p, q)`，子叶获得 `Ready(v, W ∪ {L}, q)`（父为所有者时 `W = ∅`）。同一笔 loan 覆盖的各字段各自拥有独立的 $q$；数组场景则以新鲜 SMT 数组按各维下标索引，未选中的部分保持原状。

### 访问失效（`touch` & `invalidate`）

每当读、写、移动或再借用某个位置时：

1. 收集被访问（且在权限掩码内）所有叶子上的直接借用者集合 $J$；
2. 扫描当前 $\Gamma$ 中**全部引用槽（含实参临时槽）**：若某引用叶子的 $W$ 在条件 $g$ 下与命中的 $J$ 相交，先向 $\phi$ 加入最终值归还约束 $g \Rightarrow \mathrm{resolve}(\text{叶子})$（见下节），再在同一条件下将该叶子置为 `Empty(cause=k)`；缺失子树与未命中的引用不受影响，数组上的等式仅量化有效下标。

### 最终值归还与权限回收（`resolve`、`reclaim` & `release`）

通过引用写入会更新当前值 $v$，保留原有的 $W$ 与归还义务 $p$；移动引用则将整份义务连同槽状态一并转交给新绑定。每当引用被撤销、离开作用域或被重绑时，检查器在丢弃旧句柄前对每个仍存在的叶子向 $\phi$ 加入 `resolve` 约束：

| 结束的引用叶子 | `resolve` 约束 | 含义 |
|---|---|---|
| `Ready(v, W, p)` | $p = v$ | 归还最后一次写入的值（未发生写入时即归还借入时的初值） |
| `Lent(J, W, p, q)` | $p = q$ | 子引用仍可能继续写入，将当前引用的归还义务转发给子引用 |

权限回收分为两种情形：

- **主动回收（`reclaim`）**：访问父位置后，被访问位置上的 `Lent(J, W, p, q)` 恢复为 `Ready(q, W, p)`；
- **自动释放（`release`）**：单点指令执行后，若某父叶的 $J$ 已与当前 $\Gamma$ 中所有存活引用叶子的 $W$ 均无交集，同样自动恢复为 `Ready(q, W, p)`。

父引用恢复就绪后可继续改写当前值，后续写入不会改变已归还的 $q$，直到父引用自身结束时再结算 $p$。例如对嵌套借用 `r = &mut x; s = &mut *r;`（分别分配预言 $p$ 与 $q$），执行 `*s = 5;` 后直接读取 `x` 会同时撤销两层引用：由 `s` 得到 $q = 5$，由仍处于借出状态的 `r` 得到 $p = q$，从而在回收 `x` 后直接推出 `x == 5` 并剪去 `if x == 3 { *r = 9; }` 的不可达冲突分支；若将写入值改为 `3`，该分支可达并在使用失效引用 `r` 时准确报错（对应 `demo` 中的 `prophecy` 与 `prophecy-conflict`）。

外部调用按值移交实参，由于被调方可能改写收到的任意权限单元，检查器不对移交的引用直接套用上述结束规则：若函数返回引用，选中的实际子位置同时提供 $W$ 与预言变量，返回时的当前值则由新鲜符号与 `ensures` 后件共同刻画；未被返回且可能被改写的叶子不附加额外等式，收回后其值仍保持未知。

### 死 loan 清理（`kill_unborrowed`）

在转移结果流出当前程序点、参与合流之前，检查每个普通 loan `L`：如果 $\Gamma$ 能证明其签发绑定的整棵树上**所有叶子的 $J$ 都不可能再包含 `L`**，就从所有引用叶子（含临时槽与 `Lent` 中保存的 `W`）删去 `L`。

- **直观示例**：设 `r = &mut x`（签发 `L0`）、`s = &mut *r`（签发 `L1`，故 `s` 携带 `W = {L0, L1}`）。随后执行 `r = &mut y` 重绑 `r`：旧 `*r` 上的 `J = {L1}` 消失，清理规则把 `s` 的 `W` 从 `{L0, L1}` 缩减为 `{L0}`。从此修改 `y` 不会影响 `s`，而修改 `x` 仍会通过 `L0` 正确撤销 `s`。
- **输入编号常驻**：函数入口为每个 `&'a mut` 参数分配的输入编号 `I_<param>` 没有本地签发绑定，因此永远不会被清理，专门用于在 `return` 处验证返回引用是否确实源自允许的输入生命周期。

### 分步对照示例：`return-left` vs `return-left-narrow`

假设 `extern first: for<'a> fn(r: &'a mut pair<int, int> ~ Pair(Ready(), Empty)) -> &'a mut int;`：

| 最初对 `p` 的借用写法 | `p.0` 与 `p.1` 的状态 | `s = first(r)` 携带的 `W` | 随后执行 `p.1 = 7; *s = 3;` |
|---|---|---|---|
| `r = &mut p`（`return-left`） | `p.0` 与 `p.1` 分别为 `Lent({L0}, ∅, _, q0)` 与 `Lent({L0}, ∅, _, q1)`，左右字段共享同一编号 `L0` | `{L0}` | **拒绝**：写 `p.1` 命中 `L0`，使 `s` 失效 |
| `r = reborrow(p, Pair(Ready(), Empty))`（`return-left-narrow`） | 仅 `p.0` 为 `Lent({L0}, ∅, _, q0)`，`p.1` 保持 `Ready` | `{L0}` | **通过**：写 `p.1` 不命中 `L0`，`s` 保持有效 |

### 移动与可变所有者回填

- **仿射移动**：移动绑定会清空整个源槽（部分聚合也可整体移动）。函数调用先从左到右把全部实参 `Take` 到临时槽，到调用点再统一检查权限需求与 `requires`。因此 `f(a, a)` 必然在第二个实参处失败，即使两个形参需求互不相交。
- **整块回填**：可变所有者（`let mut`）可以用同类型新值整块回填任意缺失子树，前提是所有严格祖先容器都非空（例如 `p.0` 整块为空时可写 `p.0 = replacement`，但不能直接写 `p.0.1`）。通过可变引用覆盖则要求目标上已有完整权限。

---

## Joins and Loop Fixed Points

### 共享前驱选择器的守卫合流（`merge`）

对于非循环头的汇合点，传统静态分析往往对每个变量/字段独立取并，导致丢失跨变量关联。`Engine.merge` 为每次合流引入**同一个新鲜布尔变量 `choice`**：

```text
slots'[k] = ite(choice, slots_1[k], slots_2[k])   （对所有绑定 k 共享同一个 choice）
phi'      = ite(choice, phi_1,      phi_2)
```

- 假设两条分支分别用 `L1`、`L2` 将 `x` 借给 `r`，合流后 `J_x` 与 `W_r` 分别为 `ite(choice, {L1}, {L2})` 与 `ite(choice, {L1}, {L2})`——Z3 仍然能证明 `J_x == W_r`；
- 在 `branch` 示例中，`r` 的指向与 `b != 0` 绑定在同一个 `choice` 下，从而在第二个 `if b != 0` 中自动排除不可能的冲突组合；
- 对分支守卫边，若 Z3 能证明 `phi ∧ guard` 不可满足（`UNSAT`），则剪去该不可达边并记录到 `result.excluded`。

### 循环头：有限谓词抽象与归纳过滤（`loop_entry`）

为了保证循环在有限步内收敛，循环头不使用无限增长的 `ite` 嵌套，而是采用**基于模板的归纳谓词抽象（Predicate Abstraction）**：从有限候选谓词集合出发，对每条入口边与回边单调剔除无法证明的候选直至收敛（[[Rondon08]](#references)）：

1. **引入稳定槽符号**：为循环头可见的每个绑定分配一个新鲜 SMT 常量 `sym`，并附带固定的**良构域约束（`domain`）**：
   - 每个引用叶的 $W$ 只包含本程序内的合法 loan ID；
   - 每个处于 `Lent` 状态的叶子，其直接借用者集合 $J$ 必为某个合法单元素集 $\{L\}$（即独占借用形状约束 `Lent(f) ⇒ |J_f| = 1`）。
2. **构建有限候选谓词词汇（`templates`）**：
   - 存在性 / 空槽诊断归因（`is_empty`、`cause != k`）；
   - 权限与借用成员关系：对每个叶子 `f` 与相关借用 `L`，分别包含 `¬lent_by(f, L)`、`is_lent(f) ⇒ L ∈ J_f`、`L ∉ W_f`、`present(f) ⇒ L ∈ W_f` 及底层来源存在性；
   - 整槽相等候选（`sym == 入口槽` / `sym == 种子槽`）：循环头使用独立符号槽，仅当整槽相等经归纳验证成立时才沿回边保留其中的预言字段；循环体内每次重新执行借出都会分配新鲜预言，避免重复使用同一静态 loan 编号时将多轮归还值混同；
   - 数组长度与全称量化元素谓词（`∀h ∈ [0, len). ...`）；
   - **整数阈值与关系守卫（[loop_hints.py](../state_analysis/loop_hints.py)）**：通过绑定级前后向依赖切片，只收集“可能流向循环头”与“循环头之后被使用”的整数常量（默认含 `0`）以及循环头可见变量之间的守卫比较，避免无关绑定膨胀候选集（见 [test_loop_hints.py](../tests/test_loop_hints.py)）。
3. **迭代剔除直至不动点**：每当初始入口或回边到达循环头，保留当前仍能被该边证明成立的候选谓词，丢弃无法证明的候选；候选集大小单调递减，一旦不再缩小即达到不动点。

### 可选显式循环不变量

对于涉及游标区间划分等复杂归纳性质的循环（例如每次迭代消费 `a[p]` 并把游标推进到 `p + 1`），可以在 `While` 上附加 `LoopInvariant(slots, conditions)`。求解器在初始入口和每条回边上检验不变量是否成立，并在循环体入口将其并入 `phi`（示例见 [test_refined_contracts.py](../tests/test_refined_contracts.py)）。

---

## Conservatism and Known Boundaries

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

---

## References

- **[Polonius]** Rust Polonius Borrow Checker Rules & Implementation. [rust-lang/polonius](https://github.com/rust-lang/polonius) · [Polonius Rules](https://rust-lang.github.io/polonius/rules/loans.html).
- **[Wu26]** Jinhua Wu, Yuting Wang, Zhemin Chen. *Verified Implementation of the Next-gen Borrow Checking Algorithm for Rust via Abstract Interpretation*. [arXiv:2611.06319](https://arxiv.org/abs/2611.06319), November 2026.
- **[Pak26]** Sasha Pak, Richard Willie, Umang Mathur, Fabian Muehlboeck, Alex Potanin. *Partial Borrows in Rust*. [arXiv:2611.20576](https://arxiv.org/abs/2611.20576), November 2026.
- **[Rondon08]** Patrick M. Rondon, Ming Kawaguchi, Ranjit Jhala. *Liquid Types*. PLDI 2008.
- **[RustHorn]** Yusuke Matsushita, Takeshi Tsukada, Naoki Kobayashi. *RustHorn: CHC-based Verification for Rust Programs*. [arXiv:2002.09002](https://arxiv.org/abs/2002.09002), 2020.
- **[Creusot]** Creusot User Guide — *Mutable Borrows*. [guide.creusot.rs](https://guide.creusot.rs/representation_of_types/mutable_borrows.html).
