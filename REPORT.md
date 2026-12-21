# Polonius with SMT：基于前向符号状态 $\Gamma$ 的精化借用检查

> **课程项目报告** · 软件分析技术（2026 秋）  
> **作者**：欧阳达晟  
> **说明**：本文档是面向课程评阅的自包含项目报告，系统介绍 `polonius-with-smt` 的问题动机、语言与分析设计、示例推演、实现架构、理论与实验验证以及相关工作对比。仓库内另在 `docs/` 下维护了面向开发者的模块文档与形式文法参考。

---

## 摘要

Rust 的借用检查器能够在编译期排除悬垂引用与数据竞争，但即便是表达能力强于 NLL 的新一代算法 Polonius，由于本质上是数值无关的数据流分析，面对借用安全性依赖分支条件或下标数值关系的合法程序时仍会保守误报，迫使开发者编写低效的 workaround 或退回到易引发未定义行为（UB）的 `unsafe` 代码。

本项目设计并实现了 `polonius-with-smt`：在一个带轻量规约扩展的仿射核心语言上，以纯前向延迟报错的借用分析为出发点，将借用权限、可变借用的最终值预言（prophecy variable）与路径/数值约束统一到同一个 SMT 符号状态 $\Gamma = (\text{slots}, \phi)$ 中。主要成果包括：

1. **语言与符号状态设计**：引入签名权限视图（`~ view`）、显式部分再借用（`reborrow(place, view)`）与函数/循环契约，采用类型导向的递归 SMT 权限树（`Slot(int)` / `Slot(pair)` / `Slot(array)`）及逐叶预言变量建模借用生命周期，数组以 SMT `Array` 按类型嵌套深度编码而与数组长度无关；
2. **控制流精度与收敛保证**：在非循环汇合点采用共享布尔选择器的守卫合流保留跨变量与路径关联，在循环头结合绑定依赖切片做基于模板的有限谓词抽象以保证有限步收敛；
3. **理论与多层次验证**：在不含值精化与数组下标的核心片段上给出了不弱于 Polonius Naive 的非形式化证明（$\operatorname{Accept}(N) \subseteq \operatorname{Accept}(F)$）；实现了与核心检查器零依赖的 Polonius Naive 基线（在 57 个程序上与官方 Rust Polonius CLI 的六张输出关系表逐元组一致）和独立动态借用栈具体解释器（Oracle），在 117 个程序、389 组具体执行上实现了 **0 个健全性反例**，并安全接受了 11 个被 Naive 拒绝的合法程序。

---

## 1. 背景与动机

### 1.1 Rust 借用检查与经典 Polonius 算法

Rust 采用仿射（Affine）类型系统：每个非 `Copy` 值至多被消费一次（所有权机制），同时允许通过独占可变借用（`&mut`）临时借出所有权，但要求在借用结束前不能以冲突方式访问原值——本质上禁止如下执行轨迹：

$$\text{借出 } x \;\longrightarrow\; \text{访问/修改原值 } x \;\longrightarrow\; \text{再次使用借出的引用 } p$$

经典 **Polonius** 算法 [[Polonius]](#参考文献) 采用“反向活跃性分析（Liveness Analysis）+ 正向借用流分析（Loan Analysis，类似于指针分析）”的两阶段数据流框架检查上述规则。以三语句程序 `p = &mut x; x = 10; *p = 20;` 为例：

| 程序点 | 语句与局部效果 | 反向 Liveness | 正向 Loan 传播 |
|---|---|---|---|
| 点 1 | `p = &mut x`（借出 `x`，签发 $L_0$） | 定义后 `p` live | $\operatorname{loans}(p) = \{L_0\}$ |
| 点 2 | `x = 10`（写入 `x`，invalidate $L_0$） | `p` live | $\operatorname{loans}(p) = \{L_0\}$ → **冲突报错** |
| 点 3 | `*p = 20`（使用 `p`） | `p` live | — |

在点 2，因为反向分析已知 `p` 在此处仍然活跃，正向分析又推出 `p` 可能包含被本次写操作撤销的 $L_0$，Polonius 遂在 `x = 10` 处报告借用冲突。

### 1.2 经典算法的局限与核心目标

尽管 Polonius 相比 Rust 早期采用的 NLL 精度更高，但本质上仍是**数值无关**的关系数据流分析：大量在逻辑上完全安全的程序，其借用合法性依赖于程序中的数值与条件关系（例如 `i != j` 保证 `a[i]` 与 `a[j]` 互不重叠、条件标志 `b != 0` 排除了跨分支冲突、经引用写入 `*s = 5` 后使 `x == 3` 分支不可达），经典 Polonius 无法利用这些信息，只能保守误报。

当借用检查器误报时，开发者往往只能二选一：要么编写繁琐的 **Workaround**（例如拆分数据结构或引入额外运行时检查，损害可读性与性能），要么使用 **`unsafe` 与裸指针**绕过静态检查（一旦逻辑疏漏即可能引入未定义行为 UB）。

本项目的核心出发点，正是**借助 SMT 求解器让借用安全性依赖数值与条件关系的程序也能通过检查**。沿着这一目标展开，我们发现仅有数值推理还不够，检查器必须同时具备三项相互配合的能力：

1. **路径敏感性**：数值关系来源于 `if` 守卫、赋值以及经引用的写入；检查器必须在控制流路径与汇合处保留分支条件、引用指向与借用状态之间的关联；
2. **细粒度数组部分借用**：如果借用粒度仍停留在整个数组 `a`，即使 SMT 证明了 `i != j`，也无从表达“只借出 `a[i]` 而保留 `a[j]`”；
3. **过程间部分所有权与契约**：一旦操作封装进函数调用，如果签名只能按整对象粒度表达，数值关系与局部借用信息在函数边界就会瞬间丢失。

### 1.3 引导示例：`element`

考虑如下程序：`extern` 函数 `element` 从长度为 4 的数组可变引用中取出下标 `index` 处元素的可变引用（`view` 与返回值共享生命周期 `'a`，表示返回引用的借用来源不超过 `view`），`main` 在 `i != j` 分支内尝试同时持有两个不同元素的可变引用并写入，随后再经原数组修改 `(*a)[1]`：

```rust
// 原始写法 —— Polonius Naive 拒绝
extern element: for<'a> fn(
    index: own int,
    view: &'a mut int[4]
) -> &'a mut int;

fn main<'b>(a: &'b mut int[4], i: own int, j: own int) -> void {
    if i != j {
        let view_i = &mut *a;
        let pi = element(i, view_i);
        let view_j = &mut *a;
        let pj = element(j, view_j);
        *pi = 10; *pj = 20;
        (*a)[1] = 30;
    }
    return;
}
```

Polonius 拒绝该程序的原因，正体现了要让依赖数值关系（`i != j`）的借用通过检查，上述三项能力缺一不可：
1. **签名不够精确**：仅从类型签名无法得知 `element` 只访问下标 `index`；
2. **两次借用覆盖整个数组**：两次 `&mut *a` 都尝试借出完整数组，无法共存；
3. **无法利用分支条件**：无法将进入 `if` 时的 `i != j` 纳入借用相交判定。

在我们的语言中，只需为签名、再借用与入口补充三处轻量标注，程序即可被 $\Gamma$ 检查器安全接受：

```rust
// 加入轻量标注 —— 前向 Γ + SMT 接受
extern element: for<'a> fn(
    index: own int ~ Ready(k),
    view: &'a mut int[4] ~ At(k, Ready())
) -> &'a mut int;

fn main<'b>(
    a: &'b mut int[4],
    i: own int ~ Ready(i0),
    j: own int ~ Ready(j0)
) -> void
    requires 0 <= i0, i0 < 4, 0 <= j0, j0 < 4
{
    if i != j {
        let view_i = reborrow(*a, At(i, Ready()));
        let pi = element(i, view_i);
        let view_j = reborrow(*a, At(j, Ready()));
        let pj = element(j, view_j);
        *pi = 10; *pj = 20;
        (*a)[1] = 30;
    }
    return;
}
```

后文第 3.2 节将沿着这段程序逐步展示符号状态 $\Gamma$ 的完整推演过程。

---

## 2. 语言子集与规约扩展

### 2.1 核心仿射语言子集与范围取舍

为了聚焦借用检查与 SMT 精化的核心问题，我们在 Python 中构建了一个仿 Rust 的仿射核心小语言（AST 定义见 [frontend/lab_ast.py](frontend/lab_ast.py)，完整形式文法见 [frontend/language.bnf](frontend/language.bnf)，可读表面语法渲染见 [frontend/pretty.py](frontend/pretty.py)）。语言的基本范围与有意取舍如下：

- **数据类型与引用模式**：支持数学整数 `int`、二元组 `pair<A, B>` 与定长数组 `array<T, N>`（$N \ge 0$），三者可任意递归嵌套。普通数据内部不存放引用；可变引用 `&'a mut T` 仅作为顶层绑定或函数参数/返回值出现（当前聚焦独占可变借用 `&mut T`，暂不包含共享不可变借用 `&T` 或堆分配指针）。
- **仿射所有权与求值顺序**：所有值（含 `int`）均采用仿射所有权，无隐式 `Copy`。在移动上下文（`let`、赋值右侧、函数实参、`return`）中引用变量名会移走整个绑定；在观察上下文（`if`/`while` 条件、数组下标、`len(...)`）中仅只读观察而不消费。`let mut` 绑定允许在所有严格祖先容器非空的前提下整块回填缺失子树；赋值先求右侧，函数调用先从左到右移出全部实参再检查契约。
- **下标冻结与越界终止**：`&mut a[i]` 或 `reborrow(a, At(i, ...))` 锁定的是借用当下对 `i` 求值得到的具体元素，之后修改 `i` 不改变已签发借用的目标单元；数组下标越界立即终止当次执行而不进入 UB。

### 2.2 三项轻量规约扩展

在核心语言之上，我们引入了三项轻量规约扩展（完整语法与语义见 [docs/language-and-contracts.md](docs/language-and-contracts.md)）：

1. **签名权限视图（`~ view`）** [[Pak26]](#参考文献)：在函数参数与返回值类型后附加递归权限视图 `Node`（`Full`、`Empty`、`Ready(x)`、`Pair(P, Q)`、`At(k, P)`、`Arr(h ↦ P)`、`if test then P else Q`），刻画过程间实际交付的子树权限，并绑定供契约引用的逻辑变量（例如 `At(k, Ready())` 与带前缀条件的 `Arr(h ↦ if h < 2 then Ready(xs) else Empty)`）。
2. **显式部分再借用（`reborrow(place, view)`）**：在整块借用 `&mut place` 之外，允许通过第二参数 `view` 显式指定要借出的子权限；父位置仅将选中子树置为借出状态，其余字段或数组元素继续保留可用权限。
3. **函数契约与可选循环不变量**：`main` 与 `extern` 签名支持 `requires` / `ensures`（含区间全称量词 `forall h in [lo, hi). ...`），`while` 语句支持可选的 `invariant(...) where ...`，将过程间条件与复杂游标循环性质直接纳入 Z3 求解。

---

## 3. 核心分析设计

### 3.1 从双遍数据流到纯前向符号状态 $\Gamma = (\text{slots}, \phi)$

经典 Polonius 依赖反向 liveness 才能在访问点决定是否报错，而反向数据流很难与前向积累的数值/路径约束耦合。[[Wu26]](#参考文献) 指出，反向 liveness 并非必要：改为**在访问原值处直接令所有可能冲突的引用失效（invalidate），等到后续程序真正使用该失效引用时再报错**，即可得到纯前向且在精度上等价的借用检查（仅报错位置从“修改原值处”后移至“使用失效引用处”）。

受此启发，我们在 CFG 的每个可达程序点上前向维护统一的符号状态 $\Gamma = (\text{slots}, \phi)$：
- **$\text{slots}$**：从每个绑定与临时槽到权限树的映射（SMT term），编码当前持有的权限、数值、借用关系与最终值预言；
- **$\phi$**：共享的路径约束布尔公式（SMT formula），由入口 `requires`、分支守卫、数组界内条件、函数 `ensures` 以及预言归还等式累积而成。

由此，符号执行把每条语句翻译为更新 $\Gamma$ 的逻辑函数，把每次可用性与契约检查翻译为 $\phi \models P$ 的 SMT 有效性证明义务。

### 3.2 沿着 `element` 理解状态演进：从具体下标到符号执行

在展开形式化定义之前，我们先沿着第 1.3 节加了标注的 `element` 示例直观追踪 $\Gamma$ 的变化。

#### 第一步：以具体下标 $i_0 = 1,\ j_0 = 3$ 观察状态流转

进入 `main` 并满足 `requires` 与 `if i != j` 后，路径约束为 $\phi = (0 \le i_0 < 4) \land (0 \le j_0 < 4) \land (i_0 \ne j_0)$。输入数组引用 `a` 的四个元素均为 `Ready(v_k)`，依赖集合 $W = \{I_a\}$（常驻输入借用编号）。依次执行 `if` 块内的语句（下文暂略预言字段以突出权限流转）：

1. **`let view_i = reborrow(*a, At(i, Ready()));`**（签发 $L_i$）：
   - `a[1]` 变为 `Lent({L_i})`（保留父依赖 $\{I_a\}$），`a[0], a[2], a[3]` 保持 `Ready`；
   - `view_i[1]` 获得 `Ready(v_1)` 与依赖集 $W = \{I_a, L_i\}$，其余下标为 `Empty`。
2. **`let pi = element(i, view_i);`**：
   - 先移出实参 `i` 与 `view_i`，验证 `view_i` 满足 `At(1, Ready())`；
   - 根据签名返回值 `&'a mut int` 枚举兼容子位置：仅 `view_i[1]` 交付了权限，因此 `pi` 成为 `Ready(v'_1)`（$v'_1$ 为调用后可能被改写的新鲜值），继承 $W = \{I_a, L_i\}$，`view_i` 消费清空。
3. **`let view_j = reborrow(*a, At(j, Ready()));` 与 `let pj = element(j, view_j);`**（签发 $L_j$）：
   - 因为 $j_0 = 3 \ne 1$，`a[3]` 处于 `Ready(v_3)` 且直接借用者 $J = \varnothing$，不与 $L_i$ 冲突；
   - `a[3]` 变为 `Lent({L_j})`，`pj` 获得 `Ready(v'_3)` 与 $W = \{I_a, L_j\}$，与 `pi` 安全共存。
4. **`*pi = 10; *pj = 20;`**：
   - 两者均为 `Ready`，写入更新其当前值为 `10` 与 `20`。
5. **`(*a)[1] = 30;`**：
   - 写入前检查 `a[1]` 的直接借用者集合 $J = \{L_i\}$；
   - 扫描 $\Gamma$ 中所有引用槽：凡 $W$ 与 $\{L_i\}$ 相交的引用即刻置为 `Empty`（此处 `pi` 变为 `Empty(L_i)`，而 `pj` 的 $W = \{I_a, L_j\}$ 与之不相交，保持 `Ready(20)`）；
   - `a[1]` 更新为 `Ready(30)`。此后程序不再使用 `pi`，**检查通过**。

#### 第二步：推广到真实的符号下标

真实静态分析中 $i_0, j_0$ 是未知符号整数。执行到 `(*a)[1] = 30;` 时，数组元素槽上的直接借用者集合本身是一个符号条件项：

$$J_{a[1]} = \begin{cases} \{L_i\} & i_0 = 1 \\ \{L_j\} & j_0 = 1 \\ \varnothing & i_0 \ne 1 \land j_0 \ne 1 \end{cases}$$

收回 `a[1]` 的权限时，任何满足 $J_{a[1]} \cap W_p \ne \varnothing$ 的引用 $p$ 都在对应条件下失效，更新后的槽为：

$$\begin{aligned}
\mathrm{slots}'[\texttt{a}][1] &= \mathrm{Ready}(30) \\
\mathrm{slots}'[\texttt{pi}] &= \operatorname{ite}(i_0 = 1,\ \mathrm{Empty}(L_i),\ \mathrm{Ready}(10)) \\
\mathrm{slots}'[\texttt{pj}] &= \operatorname{ite}(j_0 = 1,\ \mathrm{Empty}(L_j),\ \mathrm{Ready}(20))
\end{aligned}$$

如果随后程序错误地再执行 `*pi = 40;`，检查器要求证明 $\phi \models \neg\mathrm{is\_empty}(\mathrm{slots}'[\texttt{pi}])$，Z3 立刻给出反例 $i_0 = 1$ 并准确报 `borrow [L_i]`；同样地，如果删去 `if i != j`，在第二次 `reborrow(*a, At(j, Ready()))` 时 Z3 发现 $\phi \land (i_0 = j_0)$ 可满足，会在 $i_0 = j_0$ 路径上令 `pi` 条件失效并在 `*pi = 10;` 处准确拦截。

### 3.3 类型导向的递归 SMT 权限树与预言变量

在一般情形下，每个绑定的槽按数据类型递归构造为 Z3 Datatype：

```text
Slot(int)       = Empty(cause) | Ready(value, W, p) | Lent(J, W, p, q)
Slot(pair<A,B>) = Empty(cause) | Pair(Slot(A), Slot(B))
Slot(array<A>)  = Empty(cause) | Arr(length, header: Slot(int), elems: Array(Int, Slot(A)))
```

其核心设计包含四个要点：

1. **叶子上的两个借用集合 $J$ 与 $W$**：
   - **$J$（`borrowers`）**：记录在 `Lent` 状态的父叶子上，表示**直接借走该叶子的静态 loan 集合**（任意单次具体执行中 $|J| = 1$）；
   - **$W$（`watches` / `saved`）**：记录在引用叶子上（无论当前是 `Ready` 还是再借出后的 `Lent`），表示**该引用依赖的全部 loan（含祖先与本次借用）**；所有者的 $W$ 恒为 $\varnothing$。
2. **叶子上的预言变量 $p$ 与 $q$（prophecy variable）**：
   - 借鉴 [[RustHorn]](#参考文献) 与 [[Creusot]](#参考文献) 对可变借用“当前值”与“最终值”的区分，引用叶子在 `Ready(value, W, p)` 中同时携带当前值 `value` 与结束时归还给借出方的最终值预言 $p$；
   - 再次借出时，父叶在 `Lent(J, W, p, q)` 中保留自身的归还义务 $p$，并引入新鲜预言 $q$ 表示子引用将归还的值（所有者无上级借出方，其 $p$ 仅作占位）；
   - 两者均属于检查器内部逻辑变量，程序无法直接读取。借助 $p, q$，权限回收后父节点不必把值粗暴丢成完全未知，而是直接以 $q$ 恢复当前值，继续参与分支剪枝、数组下标分离与后件证明。
3. **诊断归因字段 `Empty(cause)`**：`cause == 0` 表示因移动或未交付而缺失（`move` 错误）；`cause == k > 0` 表示因 loan `k` 被撤销而失效（`borrow` 错误并精确指向该借用点）。
4. **数组按类型嵌套深度编码，与长度无关**：`Slot(array<A>)` 用 SMT 理论数组 $E : \mathbb{Z} \to \mathrm{Slot}(A)$ 表示元素槽，辅以逻辑长度 `length` 与独立的数组头权限 `header: Slot(int)`。因此 **SMT sort 数量仅取决于类型嵌套深度**，长度为 4 与长度为 100,000 的数组共用同一个 sort。例如对整数数组执行 `let view_i = reborrow(*a, At(i, Ready()));`（设 $i_0$ 界内且 $\operatorname{Select}(E, i_0) = \mathrm{Ready}(v, W, p)$），只需两次符号数组构造即可完成局部更新：
   $$\begin{aligned}
   E_{\texttt{view\_i}} &= \operatorname{Store}\bigl(E_{\varnothing},\, i_0,\, \mathrm{Ready}(v, W \cup \{L_i\}, q)\bigr) \\
   E'_{\texttt{a}} &= \operatorname{Lambda}\bigl(k,\, \operatorname{ite}(k = i_0,\, \mathrm{Lent}(\{L_i\}, W, p, q),\, \operatorname{Select}(E, k))\bigr)
   \end{aligned}$$
   独立 `header` 叶子还使得零长数组可正常借出与追踪来源，并区分“导航元素（仅需容器非空）”与“经引用读 `len(*r)`（需持有或能收回 `header` 权限）”。

### 3.4 借用生命周期与单点转移规则

单条原子指令执行时，单个权限叶子的状态转移如下图所示：

![权限叶子状态转移图](docs/assets/borrow-lifecycle.svg)

核心转移规则概括如下（完整细节见 [docs/design.md](docs/design.md)）：

- **签发借用（`lend`）**：若含数组下标先冻结求值并约束界内；先按视图选出目标叶子，通过 `touch` 撤销冲突引用并确定可收回值，再证明视图可用；对每个选中的 `Ready(v, W, p)` 分配新鲜预言 $q$（同一笔 loan 覆盖的不同字段各自独立，数组以新鲜 SMT 数组按坐标索引），父叶更新为 `Lent({L}, W, p, q)`，子叶获得 `Ready(v, W ∪ {L}, q)`。
- **访问失效（`touch` & `invalidate`）**：读、写、移动或再借用某位置时，收集被访问掩码内各叶子的 $J$，扫描 $\Gamma$ 中全部引用槽（含实参临时槽）：凡在条件 $g$ 下满足 $W \cap J \ne \varnothing$ 的叶子，先向 $\phi$ 加入 $g \Rightarrow \mathrm{resolve}(\text{叶子})$，再在同一条件下置为 `Empty(cause=k)`。
- **最终值归还与权限回收（`resolve`、`reclaim` & `release`）**：经引用写入只更新 $v$ 而不改变 $W$ 与 $p$；移动连同归还义务整体转交。引用被撤销、离开作用域或被重绑时，在丢弃旧句柄前对存活叶子加入 `resolve` 约束：

  | 结束的引用叶子 | `resolve` 约束 | 含义 |
  |---|---|---|
  | `Ready(v, W, p)` | $p = v$ | 归还最后一次写入的值（未写入时即初值） |
  | `Lent(J, W, p, q)` | $p = q$ | 子引用仍可能写入，将归还义务转发给子引用 |

  访问父位置触发主动回收（`reclaim`），或转移后父叶的 $J$ 已与所有存活引用的 $W$ 无交集触发自动释放（`release`），两者均将 `Lent(J, W, p, q)` 恢复为 `Ready(q, W, p)`。
- **死 loan 清理（`kill_unborrowed`）**：转移流出程序点前，若某普通 loan `L` 在其签发绑定整棵树的 $J$ 上已不可能出现，则从所有引用叶子的 $W$ 中删除 `L`。例如 `r = &mut x`（`L0`）、`s = &mut *r`（`L1`）后重绑 `r = &mut y`，旧 `*r` 上的 `J = {L1}` 消失，清理后 `s` 的 $W$ 从 `{L0, L1}` 缩为 `{L0}`，后续改写 `y` 不会误伤 `s`。输入编号 `I_<param>` 常驻不被清理，用于在 `return` 处验证返回生命周期。
- **外部调用与返回**：调用 `extern` 按值移交实参，由于被调方可能改写收到的任意权限单元，不对移交引用直接套用 `resolve`；若返回引用，由选中的候选子位置同时提供 $W$ 与预言变量，返回时的当前值由新鲜符号与 `ensures` 共同刻画，未被返回且可能被改写的叶子则不附加额外等式，收回后保持未知。

#### 补充示例一：嵌套借用与预言变量恢复（`prophecy` vs `prophecy-conflict`）

```rust
let mut x = 4;
let r = &mut x;       // L0：x 变为 Lent({L0}, ∅, _, p)，r 为 Ready(4, {L0}, p)
let s = &mut *r;      // L1：r 变为 Lent({L1}, {L0}, p, q)，s 为 Ready(4, {L0, L1}, q)
*s = 5;               // s 更新为 Ready(5, {L0, L1}, q)
if x == 3 {           // 读 x 命中 L0，同时撤销 r 与 s：
    *r = 9;           //   s 结算 q = 5；r 结算 p = q；x 收回为 Ready(p)
}                     //   ⇒ φ 推出 x == 5，分支 x == 3 不可达被剪枝，程序通过！
```

若将 `*s = 5;` 改为 `*s = 3;`（`prophecy-conflict`），收回后 `x == 3` 成立，进入分支并试图写入已失效的 `*r`，检查器在 `*r = 9;` 处准确报 `borrow [L0]`。

#### 补充示例二：字段级部分借用对照（`return-left` vs `return-left-narrow`）

设 `extern first: for<'a> fn(r: &'a mut pair<int, int> ~ Pair(Ready(), Empty)) -> &'a mut int;`：

| 对 `p` 的借用写法 | `p.0` 与 `p.1` 的状态 | `s = first(r)` 携带的 `W` | 随后执行 `p.1 = 7; *s = 3;` |
|---|---|---|---|
| `r = &mut p` | `Lent({L0}, ∅, _, q0)` 与 `Lent({L0}, ∅, _, q1)`（共享 `L0`） | `{L0}` | **拒绝**：写 `p.1` 命中 `L0`，使 `s` 失效 |
| `r = reborrow(p, Pair(Ready(), Empty))` | 仅 `p.0` 为 `Lent({L0}, ∅, _, q0)`，`p.1` 保持 `Ready` | `{L0}` | **通过**：写 `p.1` 不命中 `L0`，`s` 保持有效 |

### 3.5 控制流合流与循环不动点

1. **共享前驱选择器的守卫合流（`merge`）**：对于非循环头的汇合点，传统分析对各变量独立取并会丢失关联。本系统为每次合流引入**同一个新鲜布尔变量 `choice`**：
   $$\text{slots}'[k] = \operatorname{ite}(\text{choice},\, \text{slots}_1[k],\, \text{slots}_2[k]), \qquad \phi' = \operatorname{ite}(\text{choice},\, \phi_1,\, \phi_2)$$
   因此，若两条分支分别用 `L1`/`L2` 借出 `x` 给 `r`，合流后 Z3 仍可证明 $J_x = W_r$；若一条分支将 `r` 指向 `x` 与条件 `b != 0` 绑定，后续同条件 `if b != 0` 会自动排除跨分支的冲突组合。此外，若分支边满足 $\phi \land \text{guard}$ 为 `UNSAT`，直接剪去该不可达边。
2. **循环头：有限谓词抽象与归纳过滤（`loop_entry`）** [[Rondon08]](#参考文献)：为避免循环产生无限嵌套的 `ite`，循环头改为基于模板的有限谓词抽象：
   - **稳定槽符号与良构域**：为循环头可见的每个绑定分配新鲜 SMT 常量 `sym`，并附带合法 loan 域与独占借用形状约束（`Lent(f) ⇒ |J_f| = 1`）；
   - **有限候选模板**：涵盖空槽与诊断归因、$J/W$ 成员与来源存在性、整槽相等候选（仅在归纳成立时沿回边传递预言字段；循环体内每次借出分配新鲜预言，避免重用静态 loan 编号混同多轮归还值）、数组长度与全称量化元素谓词，以及经**绑定级前后向依赖切片**（`loop_hints.py`）裁剪出的相关整数阈值与守卫关系；
   - **单调剔除收敛**：每当入口边或回边到达循环头，保留仍可证明成立的候选、丢弃不可证明的候选；候选集大小单调递减，有限步必达不动点；
   - **可选显式 `LoopInvariant`**：对涉及游标区间划分等复杂归纳性质的循环，用户可附加 `LoopInvariant(slots, conditions)`，求解器在初始入口与所有回边上统一校验并在循环体入口并入 $\phi$。

---

## 4. 系统架构与实现

### 4.1 三路完全解耦的总体架构

项目由共享前端（`frontend/`）、两套零交叉依赖的静态检查器（`state_analysis/` 与 `baseline/`）以及独立的验证实验层（`experiments/`）组成，三条路径共享同一个 `Program` AST 与源码坐标 `(site, phase)`：

![总体架构与数据流](docs/assets/architecture-overview.svg)

### 4.2 `state_analysis/` 内部流水线与有序指令降级

核心检查器按 **“静态校验与有序指令降级 → 运行态 SMT 转移与不动点求解 → 只读查询解耦”** 三层组织（详见 [docs/architecture.md](docs/architecture.md)）：

![state_analysis 内部流水线](docs/assets/state-analysis-pipeline.svg)

其中，降级层将嵌套 AST 规整为七种按确定求值顺序排列的原子指令（`Read`、`Take`、`Lend`、`Write`、`Apply`、`Finish`、`DropSlots`），使转移语义与语法嵌套完全解耦。以引导例中的两句代码为例：

```text
// let view_i = reborrow(*a, At(i, Ready()));     // let pi = element(i, view_i);
T2 <- Read(i)                                     T4 <- Take(i)
T3 <- Lend(*a, At(T2, Ready()))                   T5 <- Take(view_i)
DropSlots(view_i)                                 T6 <- Apply(element, T4, T5)
Write(view_i, T3)                                 DropSlots(pi)
                                                  Write(pi, T6)
```

- `Read(i)` 先把下标值快照到临时槽 `T2`，确保 `Lend` 冻结原下标的同时 `i` 仍可供下一句移动；
- `Take` 从左到右移交全部实参后再执行 `Apply`，保证 `f(a, a)` 必然在第二个实参处失败；
- 求解结束后通过只读接口 `StateQueries` 暴露 `slot_at`、`loans_at`、`proves_at`，不再持有求解器 `Engine`。

### 4.3 Polonius Naive 基线与独立动态栈 Oracle

- **Polonius Naive 基线（`baseline/`）**：在同一语言的整值签名子集上实现完整的事实生成与反向 liveness + 正向关系不动点求解，用于与 $\Gamma$ 对比精度，并可导出标准输入 facts 与官方 Rust Polonius CLI 做差分检验。
- **独立动态栈 Oracle（`experiments/concrete.py`）**：完全绕过 CFG 降级与静态分析器，直接解释执行源 AST。为每个整数单元与数组头维护动态借用 tag 栈，在函数调用/返回处核对视图、逻辑变量、前后件契约与物理来源，并将运行时异常严格区分为 `Violation`（程序违规）、`BoundsExit`（数组越界终止）、`OutsideDomain`、`BadExtern`（外部实现违约）与 `StepLimit`。

---

## 5. 理论保证与实验评测

### 5.1 相对精度论证（$\operatorname{Accept}(N) \subseteq \operatorname{Accept}(F)$）

在不含值精化、数组下标与 `len` 的核心片段（`int`、嵌套 `pair`、可变引用与整值函数签名）上，我们在 [docs/forward_naive_proof.md](docs/forward_naive_proof.md) 中非形式化论证了：即便将前向分析退化为忽略数值与预言、在合流处逐叶取并的版本 $F$，其接受集合仍包含 Polonius Naive（$N$）的接受集合，即 $\operatorname{Accept}(N) \subseteq \operatorname{Accept}(F)$。

证明采用逆否命题（$F$ 拒绝则 $N$ 必拒绝）。对于借用冲突，若 $F$ 在使用点 $q$ 发现引用 $u$ 可能失效，回溯到触发失效标记的访问点 $p$，当时必有 $L \in J \cap W_u$：
1. **引理一（位置绑定）**：普通 loan $L$ 只会出现在其静态借出位置 $P_L$ 覆盖的叶子 $J$ 上，因此访问命中 $L$ 必对应 $N$ 中的 `loan_invalidated_at(L, p)`，确定覆盖 $P_L$ 也必触发 `kill_unborrowed` 清理 $W$；
2. **引理二（活跃归入 `contains`）**：按推导轮次对 Polonius 规则 R4–R6 归纳可知，若 $u$ 对应的 origin $o_u$ 在 $p$ 活跃且 $L \in \operatorname{MayW}_p(u.f)$，则 $N$ 中必有 $\operatorname{Contains}_N(p, o_u, L)$；
3. **导出冲突**：因 $p$ 之后存在通向 $q$ 的使用或移交路径，$o_u$ 在 $p$ 活跃；结合两条引理，R7/R8 推出 `loan_live_at(L, p)` 并在 $p$ 报错。移后使用与返回生命周期（常驻输入编号对应 R1–R3 与 R9）同理可证。

### 5.2 独立动态栈 Oracle 与静态判定对照

在 [experiments/cases.py](experiments/cases.py) 的 **117 个程序、389 组（输入 × 外部实现）组合**上运行完整对照实验（默认步数预算 128 步，详情见 [docs/evaluation.md](docs/evaluation.md)）：

#### 表 1：$\Gamma$ 静态判定与具体执行 Oracle 对照

| 实验组 | $\Gamma$ 判定 | 程序数 | 正常完成 | `Violation` | 下标越界终止 | 输入不满足前件或视图 |
|---|---|---:|---:|---:|---:|---:|
| 核心 `int` / `pair` | 接受 | 36 | 70 | **0** | 0 | 0 |
| 核心 `int` / `pair` | 拒绝 | 36 | 28 | 43 | 0 | 0 |
| 数组 `array` | 接受 | 12 | 33 | **0** | 30 | 0 |
| 数组 `array` | 拒绝 | 14 | 43 | 19 | 32 | 0 |
| 外部函数 `extern` | 接受 | 8 | 34 | **0** | 6 | 3 |
| 外部函数 `extern` | 拒绝 | 11 | 30 | 17 | 0 | 1 |
| **合计** | — | **117** | **238** | **79（$\Gamma$ 接受组为 0）** | **68** | **4** |

#### 表 2：$\Gamma$ 与 Polonius Naive 静态判定对照（117 程序）

| $\Gamma$ 判定 | Naive 接受 | Naive 拒绝 | 超出 Naive 语言 | 合计 |
|---|---:|---:|---:|---:|
| $\Gamma$ 接受 | 35 | **11** | 10 | 56 |
| $\Gamma$ 拒绝 | 1（`array-header-full`） | 50 | 10 | 61 |

关键观察：
1. **未观察到健全性反例**：在全部 389 组执行中，$\Gamma$ 接受的程序对应 176 组（137 组正常完成、36 组下标越界终止、3 组输入不满足入口条件），均未触发 `Violation`，且无步数耗尽或外部实现违约。
2. **核心片段不弱于 Naive 且整体精度更高**：在核心 `int` / `pair` 组的 72 个程序中，Naive 接受的 34 个程序全部被 $\Gamma$ 接受；在 Naive 支持的 97 个程序中，共有 **11 个**被 Naive 拒绝而被 $\Gamma$ 安全接受（核心组为 `snapshot-y` 与 `prophecy-guard-unreachable`，数组与 `extern` 组共 9 个）。
3. **可变借用最终值推理**：`prophecy-guard-unreachable` / `reachable` 在两分支经引用写入 `1` 或 `2`，读取所有者后 $\Gamma$ 通过预言变量推出最终值只能为 `1` 或 `2`，准确放行检查 `0` 的不可达分支并拒绝检查 `1` 的可达冲突；`array-prophecy-distinct` / `overlap` 经引用改写下标后，恢复下标最终值准确区分 `arr[0]` 与 `arr[pos]` 分离或重叠。
4. **唯一“Naive 接受但 $\Gamma$ 拒绝”的扩展组案例（`array-header-full`）**：程序借出整个数组后先读 `len(a)` 再读 `len(*r)`。`baseline` 将数组长度编码为常量而放行；$\Gamma$ 与具体解释器都将 `header` 建模为独立权限，读 `len(a)` 撤销了 `*r` 的数组头权限，两者均在第二次 `len(*r)` 时报错。
5. **多实现外部函数的非确定性（`extern-choose-write-0`）**：同一外部签名挂接分别返回 `a[0]` 与 `a[1]` 的两份实现；调用方改写 `a[0]` 后再使用返回值时，$\Gamma$ 正确拒绝，改写 `a[2]` 后两份实现均正常完成且 $\Gamma$ 接受。

### 5.3 官方 Rust Polonius CLI 差分验证与测试覆盖

- **官方 CLI 逐元组差分**：在 [tests/test_baseline.py](tests/test_baseline.py) 的 **57 个基线程序**上，将同一份输入 facts 分别交给 Python 版 Naive 求解器与官方 Rust Polonius CLI（commit `bfd4c945` 的 `Naive` 模式），6 张输出表（`errors`、`move_errors`、`subset_errors`、`loan_live_at`、`origin_live_on_entry`、`origin_contains_loan_at`）**逐元组完全一致**。
- **回归测试覆盖**：`tests/` 共 11 个测试模块、**152 项单元测试**（覆盖 AST、表面语法渲染、逻辑权限树、预言变量、循环提示切片、数组与契约、状态转移及负对照 `BadExtern` 校验），另有 5 个 AST doctest 全部通过。

### 5.4 运行耗时与可扩展性

在本地 Windows 环境（Python 3.14 + `z3-solver`）下实测全部 117 个基准程序的静态分析耗时，并与 Polonius Naive 基线（97 个支持程序）对比如下：

| 引擎 / 分组 | 程序数 | 总耗时 | 中位数 | P95 / 最大值 |
|---|---:|---:|---:|---:|
| Polonius Naive（基线） | 97 | 0.09 s | 0.83 ms | — / 3.56 ms |
| $\Gamma$ + SMT · 核心 `int` / `pair` | 72 | 82.11 s | 91.2 ms | — / 19.52 s |
| $\Gamma$ + SMT · 数组 `array` | 26 | 39.55 s | 99.9 ms | — / 13.38 s |
| $\Gamma$ + SMT · 外部函数 `extern` | 19 | 7.54 s | 51.2 ms | — / 5.78 s |
| **$\Gamma$ + SMT · 全部汇总** | **117** | **129.21 s** | **91.1 ms** | **11.61 s / 19.52 s** |

耗时分布呈现明显的“常规低延迟 + 循环长尾”特征：
- **非循环与常规分支/数组/契约用例耗时很低**：三组的中位数均在 50–100 ms 之间，可在交互式检查中快速返回；
- **主要开销集中在循环头谓词过滤**：耗时前五的用例全部含 `while` 循环（`loop-backedge-kill` 19.5 s、`loop-storage-distinct` 19.4 s、`loop-storage-same` 17.8 s、`loop-backedge-keep` 16.2 s、`array-loop-reclaim-first` 13.4 s），原因是在循环头对多个候选模板逐一调用 Z3 验证归纳保持，成为当前最主要的性能瓶颈。

此外，在设计层面通过两项机制保障求解规模可控：
- **大数组不按长度展开**：在回归测试中，长度为 `100_000` 的嵌套数组 `array<pair<int, int[3]>, 100000>` 与短数组共用同一组 Z3 Datatype sort，避免按元素展开导致的公式爆炸；
- **绑定依赖切片控候选膨胀**：对 `i = 0; while i < n { i = i + 1; }`，即便在循环后额外加入 8 个取值各异的无关绑定，`loop_hints.py` 仍将初始候选数恒定控制在 32 个、收敛后保留 8 个（见 [tests/test_loop_hints.py](tests/test_loop_hints.py)）。

---

## 6. 相关工作对比

本项目站在多条研究路线的交汇处，与所参考的核心工作对比如下：

| 相关工作 | 核心思路与定位 | 与 `polonius-with-smt` 的关系与区别 |
|---|---|---|
| **Polonius** [[Polonius]](#参考文献) | 反向 liveness + 正向 loan 关系的 Datalog 数据流借用检查 | 本项目的参考基线与对照对象；本项目将其推广到路径敏感、数组下标精化与部分所有权 |
| **Wu et al.** [[Wu26]](#参考文献) | 提出访问处失效、使用处延迟报错的纯前向抽象解释借用检查 | 本项目纯前向延迟报错语义的理论出发点；在此基础上引入 SMT 符号状态 $\Gamma$、数组与函数契约 |
| **Partial Borrows in Rust** [[Pak26]](#参考文献) | 在函数签名与类型系统中引入字段级部分借用视图 | 启发了本项目的签名权限视图 `~ view`；本项目将其进一步扩展到依赖整数值的数组元素/区间视图并与 SMT 求解联动 |
| **RustHorn / Creusot** [[RustHorn]](#参考文献) [[Creusot]](#参考文献) | 用预言变量编码 `&mut` 的当前值与最终值，将可变借用规约为纯逻辑/CHC 验证 | 借鉴了逐叶预言变量与 `resolve` 思想；与面向全功能验证的 Creusot 不同，本项目将其直接嵌入前向借用检查器内部，用恢复出的最终值反哺路径剪枝与下标借用分离 |
| **Liquid Types** [[Rondon08]](#参考文献) | 从有限逻辑限定词集合出发，单调剔除不可证明候选以求精化类型不动点 | 启发了本项目循环头 `loop_entry` 的有限模板谓词抽象与归纳过滤机制 |

---

## 7. 已知局限与未来工作

### 7.1 已知保守性与语义边界

1. **静态 loan 编号粒度**：一次借用覆盖多叶子（如 `r = &mut p`）或循环体同一语法借用点在多轮迭代中重用同一静态编号 `L` 时，收回其一会保守撤销整笔 `L`（重签发只初始化新引用，不会复活旧空槽；且每次借出分配新鲜预言，不会混同多轮归还值）。
2. **Z3 超时的保守处理**：主求解器默认单次查询超时 `1500ms`，轻量候选/清理求解器上限 `100ms`；一旦返回 `unknown`，候选过滤保守丢弃该谓词、证明义务保守报错，绝不放行不安全程序。
3. **零权限引用返回的语义边界**：对于形如 `fn main<'a>(p: &'a mut int ~ Empty) -> &'a mut int ~ Empty` 的签名，`return p;` 会因空槽报移动错误，而 `let mut x = 0; return &mut x;` 在削弱至无可用叶子的 `Empty` 视图后，逐叶来源检查无法识别局部存储。若要将零权限引用视作“可传递但不可解引用的句柄”，还需另行约定其移动与存储存活语义，目前有意保留。

### 7.2 总结与未来工作

本项目在一个仿 Rust 的仿射核心语言上，实现了零依赖基线的前向符号状态 $\Gamma$ + SMT 精化借用检查器，将路径敏感性、数组下标部分借用、过程间部分所有权与预言变量最终值推理统一到同一套类型导向的 SMT 权限树框架中，并通过理论相对精度分析、57 程序官方 Polonius CLI 差分测试以及 117 程序 × 389 次独立动态借用栈执行检验验证了实现的有效性。

未来可在三个方向继续推进：
- **优化循环头求解性能**：针对上述 `while` 循环的长尾耗时，可通过批量反例驱动过滤（一次 `SAT` 模型同时淘汰多条不成立候选，类似 Houdini/ICE 思路）显著减少循环头 Z3 调用次数；
- **形式化健全性证明**：在现有经验性 Oracle 检验之上，建立符号状态 $\Gamma$ 与具体动态借用栈语义之间的模拟关系，给出完整的形式化健全性证明；
- **支持共享不可变借用（`&T`）**：在现有独占可变借用状态机上扩展只读共享计数/共存语义，覆盖更完整的 Rust 借用模型；
- **面向真实语言前端的桥接**：尝试对接 Rust MIR 子集，评估该方法在真实代码片段上的精度收益与求解开销。

---

## 参考文献

- **[Polonius]** Rust Polonius Borrow Checker Rules & Implementation. [rust-lang/polonius](https://github.com/rust-lang/polonius) · [Polonius Rules](https://rust-lang.github.io/polonius/rules/loans.html).
- **[Wu26]** Jinhua Wu, Yuting Wang, Zhemin Chen. *Verified Implementation of the Next-gen Borrow Checking Algorithm for Rust via Abstract Interpretation*. [arXiv:2611.06319](https://arxiv.org/abs/2611.06319), November 2026.
- **[Pak26]** Sasha Pak, Richard Willie, Umang Mathur, Fabian Muehlboeck, Alex Potanin. *Partial Borrows in Rust*. [arXiv:2611.20576](https://arxiv.org/abs/2611.20576), November 2026.
- **[Rondon08]** Patrick M. Rondon, Ming Kawaguchi, Ranjit Jhala. *Liquid Types*. PLDI 2008.
- **[RustHorn]** Yusuke Matsushita, Takeshi Tsukada, Naoki Kobayashi. *RustHorn: CHC-based Verification for Rust Programs*. [arXiv:2002.09002](https://arxiv.org/abs/2002.09002), 2020.
- **[Creusot]** Creusot User Guide — *Mutable Borrows*. [guide.creusot.rs](https://guide.creusot.rs/representation_of_types/mutable_borrows.html).

---

## 附录：快速复现指南

在 `polonius-with-smt/` 目录下配置 Python 与 `z3-solver` 环境（见 [requirements.txt](requirements.txt)）后，可执行以下命令一键复现本文全部示例、测试与对照实验：

```powershell
# 1. 运行内置演示（共 17 个示例，可对比 --engine baseline）
.\.venv\Scripts\python.exe -m demo --list
.\.venv\Scripts\python.exe -m demo array --show-code
.\.venv\Scripts\python.exe -m demo prophecy --show-code
.\.venv\Scripts\python.exe -m demo reborrow-snapshot --show-code

# 2. 全部单元测试（11 模块 152 项）与 AST doctest（5 项）
.\.venv\Scripts\python.exe -m unittest discover -s tests -v
.\.venv\Scripts\python.exe -m doctest frontend/lab_ast.py

# 3. 117 个程序 × 389 次具体执行 Oracle 对照实验
.\.venv\Scripts\python.exe -m experiments.borrow_check
```

官方 Rust Polonius CLI 差分测试的构建与复现步骤详见 [docs/evaluation.md](docs/evaluation.md)。
