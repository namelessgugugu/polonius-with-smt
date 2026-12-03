# Polonius 风格借用检查实验

本项目在一个仿 Rust 的仿射小语言上实现了两个独立检查器。`refined` 对每个 CFG 程序点的 Γ 做前向不动点分析，用 Z3 判断借用权限、值谓词和函数契约。`baseline` 在原语言上运行 Polonius Naive，供整值签名的程序对照。程序直接用 Python AST 构造。[语言语法](frontend/language.bnf) · [AST](frontend/lab_ast.py)

共享语言与 CFG 构造在 `frontend/`，Naive 基线在 `baseline/`，前向 Γ 的指令、权限树和求解器在 `state_analysis/`。两个检查器的公开入口分别是 `baseline.analyze` 和 `state_analysis.analyze`。[项目架构图](docs/architecture.md)

## 运行

在本目录的 PowerShell 中执行下面的命令。默认引擎是 `refined`。

```powershell
.\.venv\Scripts\python.exe -m baseline_demo array
.\.venv\Scripts\python.exe -m baseline_demo equal-index
.\.venv\Scripts\python.exe -m baseline_demo partial-reborrow
.\.venv\Scripts\python.exe -m baseline_demo return-left
.\.venv\Scripts\python.exe -m baseline_demo return-left-narrow
.\.venv\Scripts\python.exe -m baseline_demo take-at
.\.venv\Scripts\python.exe -m baseline_demo array --engine baseline
```

| 用例 | refined | 观察什么 |
|---|---|---|
| `array` / `equal-index` | 通过 / 拒绝 | 唯一的改动是把 `i < k` 改成 `i ≤ k`。结合 `k ≤ j`，前者可以在借出 `a[j]` 后继续使用指向 `a[i]` 的引用。Naive 对两个程序均报错。 |
| `pair-split` / `partial-reborrow` | 拒绝 / 通过 | 把所有者直接传入函数会使旧的字段借用失效。显式再借用左字段，则父引用保留右字段及其值。 |
| `take-at` | 通过 | 写入 `a[i] = 40` 后把 `i, a` 整体交给外部函数。调用者根据后件证明返回整数等于 40。 |
| `reborrow-snapshot` | 通过 | 父引用改指 `y` 之后，子引用仍持有创建当时指向 `x` 的来源。Naive 在写 `y` 时报错。 |
| `loop` / `safe-loop` | 拒绝 / 通过 | 第一轮末尾的重新借用决定下一轮写入是否使引用失效。 |
| `guard` / `guard-conflict` | 通过 / 拒绝 | 借用冲突所在的分支分别不可达、可能到达。 |

## Γ、访问与移动

一个程序点的状态是 `Gamma(slots, phi)`。每个绑定 ID 和实参临时槽映射到一个 Z3 项，所有项共享同一组路径约束 `phi`。类型深度决定 SMT sort 的个数，数组长度不决定槽的个数。

```text
Slot(int)        = Empty | Ready(v, W) | Lent(J, W)
Slot(pair<A,B>)  = Empty | Pair(Slot(A), Slot(B))
Slot(array<A>)   = Empty | Arr(n, header, Array(Int, Slot(A)))
```

**`J` 和 `W` 都是静态 loan 编号的 SMT 集合。** 每次执行中，独占借出的叶子只有一个直接借用者。签发 `L` 时，每个选中的父叶变为 `Lent({L}, W父)`。子引用对应叶的依赖集合是 `W父 ∪ {L}`，可以同时包含祖先和本次借用。所有者的 `W` 为空。对 `&mut a[i]`，借用当时的下标决定在哪个数组槽写入 `{L}`。之后修改变量 `i`，已经写入的槽保持原位。数组头也遵循同一条规则。[逻辑叶与数组槽](state_analysis/logical_tree.py)

访问所有者或父引用时，检查器收集被访问叶上的 `J`。任何引用叶（含实参临时槽）的 `W` 与这些编号相交，就在该来路上变为 `Empty`。当一个父叶的 `J` 与所有存活引用叶的 `W` 都没有交集时，`Lent(J, W父)` 恢复成 `Ready(新未知值, W父)`。查询 `.blocked_by` 返回各条来路上所有可能的直接借用者。

在转移结果参与合流前，如果 Γ 能确定所有叶子的 `J` 都不含普通 loan `L`，就从所有引用叶的 `W` 删去 `L`，包括临时槽和 `Lent` 保存的 `W`。例如 `r = &mut x`、`s = &mut *r` 分别签发 `L0`、`L1`，随后让 `r` 改指 `y`，`s` 的 `W` 会从 `{L0, L1}` 变为 `{L0}`。任何可能仍有直接借用者的编号都会保留。输入编号 `I_p` 常驻，供返回检查识别输入生命周期。[前向转移与返回检查](state_analysis/transfer.py)

例如 `first(r)` 接受指向 pair 左字段的部分视图，并返回该整数的引用 `s`。调用方最初怎样借用，决定了它能否在使用 `s` 之前写 `p.1`。

| 最初的借用 | 返回 `s` 时父槽 `p.1` 的状态 | `p.1 = 7; *s = 3;` |
|---|---|---|
| `r = &mut p` | `Lent({L}, ∅)`，左右字段共享同一个编号，`s` 仍携带它 | 拒绝，写右字段会撤销 `L` |
| `r = Reborrow(p, PairNode(Ready(), Empty()))` | `Ready`，这次借用只在左字段写入 `J` | 通过 |

一次借用覆盖多个位置时，这笔 loan 一起归还。循环重用借用点的编号时也有相同的保守性。若两轮借出的不同元素都带有 `L`，收回其中一个元素会使两版引用一起失效。后来重新签发 `L` 只初始化新引用，旧的空槽继续为空。[按字段归还的对照](tests/test_pair_ownership.py) · [下标与循环用例](tests/test_refined_contracts.py)

移动一个绑定会清空整个源槽，部分聚合也可整体移动。调用先从左到右移动全部实参，到调用点再逐一检查仍存活的临时槽。签名的 `Empty` 是零需求，交付给接收方的对应子树就是 `Empty`。因此 `f(a,a)` 在第二个实参上失败，即使两个形参要求不相交。若要保留父引用的另一部分，可以先构造 `Reborrow(Deref(p), PairNode(Ready(), Empty()))`，再传入这个子引用。

可变所有者可以用新值整块回填任何缺失子树，前提是每个严格祖先容器都存在。例如 `p.0` 整块为空时，可以写 `p.0 = replacement`，直接写 `p.0.1` 会被拒绝。通过引用覆盖必须已持有目标的权限。数组头单独携带权限，零长数组也可被借出、失效及检查返回来源。仅导航的数组视图能定位获准元素，经引用显式读取数组长度还需要数组头。源语言目前声明定长数组，内部通过逻辑长度、任意界内下标、`select` 与 `store` 处理嵌套数组。下标越界终止该次执行。

## 给函数写契约

`main` 和 `extern` 使用同一套签名。下面的外部函数接收第 `k` 个元素，返回值等于该元素的入口快照。调用方须证明 Node 需求和所有 `requires`。检查函数体时从这些条件出发，在正常返回处检查结果权限、来源及所有 `ensures`。外部函数由声明给出行为契约。[完整调用例](baseline_demo.py) · [契约回归](tests/test_refined_contracts.py)

```python
from frontend.lab_ast import At, Compare, Extern, IntArray, IntType, Own, Param, Ready, Signature, Var

k, x, y = map(Var, ("k", "x", "y"))
take_at = Extern("take_at", Signature(
    lifetimes=(),
    params=(Param("i", Own(IntType(), need=Ready("k"))),
            Param("a", Own(IntArray(4), need=At(k, Ready("x"))))),
    result=Own(IntType(), need=Ready("y")),
    requires=(Compare("<=", 0, k), Compare("<", k, 4)),
    ensures=(Compare("==", y, x),),
))
```

`Full()` 要求完整值及数组头，是省略需求时的默认值。`PairNode(P,Q)` 递归描述字段。`At(k,P)` 选择一个界内元素，其捕获按该点绑定。`Arr("h",P,header=False)` 描述每个界内下标，可用 `When(test, yes, no)` 表示范围。比如 `Arr("h", When(Compare("<", Var("h"), 2), Ready("xs")))` 允许在纯条件中使用 `xs[0]` 和 `xs[1]`，直接使用 `xs[2]` 会因快照未定义而失败。嵌套数组的快照按层索引。在纯条件里，入口快照在整次调用中固定，结果使用新的绑定名。需求可以依赖更早的形参或同一个 pair 的左字段。旧的 pair 字段视图 `@{.0}` 会转换成对应的 Node 需求。

整段数组的值也可以写进后件。例如 `ForAllIndex("h", 1, 4, Compare("==", Index(after,h), Index(before,h)))` 要求区间 `[1,4)` 上每个结果元素等于对应的入口快照。每个被比较的快照都须在相应下标处有定义。

外部函数返回可变引用时，检查器考虑声明生命周期允许、且实际交付权限足以提供结果的每个兼容子位置。可以来自不同实参、字段或动态选择的元素。一份返回值的所有权限须来自同一个候选子位置。返回值中可被更改的整数获得新值，再受后件约束。

### 零权限引用返回时的已知问题

对于签名 `fn main<'a>(p: &'a mut int ~ Empty) -> &'a mut int ~ Empty`，`return p;` 会报告 `move of empty p`，而 `let mut x = 0; return &mut x;` 会通过。入口按需求交付零权限时，引用槽已经成为 `Empty`。返回检查也会先削弱到结果视图，视图中没有可用叶时，逐叶检查无法识别局部存储。只返回数组前缀且不交付数组头时，空前缀也会遇到这个问题。

如果把这种引用解释为只能传递的指针，还需约定它能否再次移动，以及返回时对底层存储的存活有何要求。这项语义决定暂时保留，两种行为均可用上述签名复现。[返回检查](state_analysis/transfer.py) · [权限削弱](state_analysis/logical_tree.py)

## 分支与循环

条件在当前 Γ 上按求值顺序观察操作数。分支合流用同一个前驱选择条件 `b` 合并所有槽及路径公式。假设两个分支分别用 `L1` 和 `L2` 将 `x` 借给 `r`，合流后的 `J_x` 与 `W_r` 都是 `ite(b, {L1}, {L2})`，仍可证明 `J_x = W_r`。非精化证明中的逐字段合流则让两个集合各自取并。循环头使用稳定槽符号，把每条入口和回边投影到有限候选谓词上，反复移除无法证明的候选。只有 Z3 能排除反例时，检查器才允许依赖某项义务或剪去一条边。[工作表与循环头](state_analysis/solver.py) · [非精化分析的合流](forward_naive_proof.md)

循环头对每个叶子 `f` 和该绑定上的每个普通借用点 `L`，分别检验 `Lent(f) ⇒ L ∈ J_f` 和 `Lent(f) ⇒ L ∉ J_f`。引用叶的 `W_f` 同样按成员检验，条件是叶子处于 `Ready` 或 `Lent`。独占借用另有一条固定的形状约束 `Lent(f) ⇒ |J_f| = 1`。例如，入口和回边分别带来 `{L0}` 和 `{L1}`，`L2` 只在循环后借用同一绑定。循环头能排除 `L2`，也能证明已借出的叶子恰由 `L0`、`L1` 中的一个借走。[循环头借用测试](tests/test_state_analysis.py)

整数比较的阈值按绑定选取，既来自可能到达循环头的赋值和守卫，也来自后续使用该值的守卫、契约及显式不变量。移动、调用和返回都参与这项依赖追踪。每个整数槽以 0 为基本阈值。同一绑定在相关 CFG 区域内的多次定义可能贡献多余候选。以 `i = 0; while i < n { i = i + 1; }` 为例，循环后八个未使用的绑定全部取 0 或分别取 101 到 108，两种写法各产生 32 个初始候选，最终各保留 8 个。[候选选取](state_analysis/loop_hints.py) · [对照用例](tests/test_loop_hints.py)

可选的 `While(..., invariant=LoopInvariant(slots, conditions))` 描述归纳所需的权限和值，初始入口和回边都要证明。测试中，游标 `p` 与数组一起传给 `advance`。不变量要求 `0 ≤ p ≤ n` 及每个 `h ≥ p` 的界内元素可读，函数后件给出新游标 `p+1`。这个循环能验证到退出处的 `p = n`。把不变量改成 `p = 0` 会在回边上失败。复杂区间需要显式写出，求解超时也可能使安全程序被拒绝。接受方向依赖外部函数遵守签名和输入独占权限的约定，目前由回归用例检验。[循环与嵌套数组用例](tests/test_refined_contracts.py)

## 独立检验

在项目目录运行全套实验、只运行一组，或查看单个程序在每组输入和外部实现上的结果。

```powershell
.\.venv\Scripts\python.exe -m experiments.borrow_check
.\.venv\Scripts\python.exe -m experiments.borrow_check --group array
.\.venv\Scripts\python.exe -m experiments.borrow_check --group extern
.\.venv\Scripts\python.exe -m experiments.borrow_check --case extern-choose-write-0
```

每个源程序运行一次 refined Γ，原 baseline 支持的程序也运行一次 Naive。具体解释器直接执行源 AST，为每次动态借用分配新编号，并在每个整数和数组头上维护引用栈。再借用时固定被选中的实际存储单元，经祖先访问时撤销相应单元上的后代。数组组枚举了负下标、界内下标、上界、下标相等和不相等，并覆盖嵌套字段、整块回填和循环重签发。[生成程序](experiments/cases.py) · [执行器](experiments/concrete.py)

外部函数组使用 12 份不同的声明与函数体组合。调用先从左到右移动所有实参，再一起核对权限和前件、冻结入口快照。执行具体函数体后，解释器核对结果权限、后件和返回引用的实际来源。它在有限数组上逐项检验 `ForAllIndex`，按物理单元识别子位置。同一签名可以连接多份实现，例如返回不同实参，或在返回前改变决定结果视图的下标。`extern-loop-cursor` 在循环中每轮只交付一个下标，函数体写入该元素并返回下一游标。各实现也单独作为 main 检查过。负对照故意改坏后件、改写未获准的下标或返回另一个输入生命周期，用来检验解释器能否把责任定位到外部实现。[具体权限与快照](experiments/concrete_views.py) · [边界检验](tests/test_array_contract_experiment.py)

| 组别 | Γ 判定 | 程序数 | 正常完成 | 借用、移动或契约违规 | 程序下标越界终止 | main 输入不满足前件或权限需求 |
|---|---|---:|---:|---:|---:|---:|
| 核心 int / pair | 接受 | 35 | 68 | 0 | 0 | 0 |
| 核心 int / pair | 拒绝 | 35 | 27 | 42 | 0 | 0 |
| 数组 | 接受 | 11 | 31 | 0 | 30 | 0 |
| 数组 | 拒绝 | 13 | 43 | 17 | 32 | 0 |
| 外部函数 | 接受 | 8 | 34 | 0 | 6 | 3 |
| 外部函数 | 拒绝 | 11 | 30 | 17 | 0 | 1 |

表中的执行次数按输入与实现的组合计算。共 113 个程序、381 组组合，默认每次最多执行 128 个语句或循环条件。这批组合均在预算内，配套外部实现均履行了当次调用的契约。程序表达式中的下标越界会终止这次执行，形参需求 `At(k, ...)` 越界则属于调用方未能提供所需权限。出现 Γ 放行的具体违规、核心片段的精度反例、外部实现违约或预算耗尽时，命令以非零状态退出。扩展组中 Naive 接受而 Γ 拒绝的程序逐例输出。实验范围是所列输入和具体函数体，零权限引用返回沿用上面的已知问题。

- 核心片段中，Naive 接受的 34 个程序全部被 Γ 接受，Γ 还接受了 `snapshot-y`。数组组的 `array-header-full` 出现相反的判定。程序借出整个数组后先读 `len(a)`，再读 `len(*r)`。baseline 前端把长度编成常量，Γ 和具体解释器按数组头权限在第二次读取时报错。这个差异会在输出中列出。核心片段的相对精度命题限定在不含 `len` 的语言上。[baseline 的长度处理](baseline/lowering.py) · [相对精度命题](forward_naive_proof.md)
- 在 `extern-choose-write-0` 中，外部函数可以返回指向 `a[0]` 或 `a[1]` 的输入引用。调用方写 `a[0]` 后再使用返回值。同一输入在第一种实现上报借用错误，在第二种实现上正常完成，Γ 拒绝这个调用方。把写入改到 `a[2]` 后，两种实现都正常完成，Γ 也接受。[运行与结果分类](experiments/borrow_check.py)

## 检查结果与复现

```python
from baseline_demo import affine
from state_analysis import analyze

result = analyze(affine())
point = result.point_at("body[3]", "write")
assert result.accepted
assert result.slot_at(point, "x").status == "dagger"
assert result.slot_at(point, "x").blocked_by == {"L0"}  # 所有者叶上的 J
assert result.loans_at(point, "s") == {"L0"}
```

`result.nodes[point].slots` 保存实际传播的 SMT 项。`slot_at` 提供只读查询，可接 `field_at((0,1))` 或 `index_at(2)` 查看子树。`proves_at` 检查该点能否证明一个比较。`diagnostics` 记录发生错误的语句和求值阶段。[结果查询接口](state_analysis/results.py)

```powershell
.\.venv\Scripts\python.exe -m unittest discover -s tests -v
.\.venv\Scripts\python.exe -m doctest frontend/lab_ast.py
```

Naive 差分测试将 Python 求解器与官方 CLI 的六类输出逐元组比较。这里默认使用工作区中的 `..\.work\polonius-baseline-ref\upstream\target\debug\polonius.exe`，也可以通过 `POLONIUS_BIN` 指定。原语言程序可导出官方 CLI 接收的 facts。[差分测试](tests/test_baseline.py) · [官方对照版本](https://github.com/rust-lang/polonius/tree/bfd4c945b7713d0e66a3cde80475d9a4494740df)

```powershell
.\.venv\Scripts\python.exe -m baseline_demo branch --engine baseline --facts ..\.work\branch-facts
& ..\.work\polonius-baseline-ref\upstream\target\debug\polonius.exe -a Naive --show-tuples -v -o ..\.work\branch-output ..\.work\branch-facts
```

重建环境时用 Python 3.14 在本目录运行 `python -m venv .venv`，再运行 `.\.venv\Scripts\python.exe -m pip install -r requirements.txt`。
