# Language and Contracts

`polonius-with-smt` 定义了一个仿 Rust 的仿射核心小语言（正式文法见 [language.bnf](../frontend/language.bnf)）。

---

## Core Semantics

1. **值与类型**：
   - 数据类型包括数学整数 `int`、二元组 `pair<A, B>` 与定长数组 `array<T, N>`（$N \ge 0$），三者可任意递归嵌套。
   - 普通数据内部不能存放引用；可变引用 `&'a mut T` 只能作为顶层绑定或函数参数 / 返回值出现，生命周期 `'a` 用于声明返回引用与输入引用之间的来源关系。
2. **Affine 所有权、可变性与求值顺序**：
   - 所有值（包括 `int`）均采用仿射所有权，没有隐式 `Copy`：在**移动上下文**（`let` / 赋值右侧、函数实参、`return`）中引用变量名会移走整个绑定，原绑定不再可用（部分缺失的聚合也可整体移动）。
   - 在**观察上下文**（`if` / `while` 条件、数组下标 `a[term]`、`len(...)`）中仅只读观察整数或长度，不消费绑定，可重复读取同一位置。
   - `let` 绑定不可重新赋值；`let mut` 绑定可用同类型新值覆盖，或在到目标的每个严格祖先容器均存在的前提下整块回填缺失子树（例如 `p.0` 整块缺失时可写 `p.0 = v`，但不能直接写 `p.0.1`）。通过引用覆写则要求目标已持有完整权限。
   - **求值顺序**：赋值先求右侧；移动上下文中的加减从左到右消费操作数（因此 `i = i + 1;` 可以在一次赋值中合法回填 `i`）；函数调用先从左到右移出全部实参，再统一检查形参权限视图与前件。
3. **独占可变借用与再借用**：
   - `&mut place` 借出整个 `place` 的独占可变权限；`reborrow(place, view)` 仅借出 `view` 指定的子权限，父位置保留未借出的其余部分。
   - **重叠与分离**：聚合与其字段或元素重叠；pair 的 `.0` 与 `.1` 互不重叠；数组不同下标的元素互不重叠；数组头（经引用显式读取 `len(*r)` 所需权限）独立于各个元素。
   - **下标冻结**：`&mut a[i]` 或 `reborrow(a, At(i, ...))` 锁定的是借用当下对 `i` 求值得到的具体元素；之后改写变量 `i` 不会改变该引用指向的存储单元。
   - **收回与失效**：访问所有者或父引用会收回对应位置的权限，并使所有与之重叠的后代引用失效；后续再读写或解引用已失效的引用即构成借用违规。
4. **控制流、作用域与越界行为**：
   - `if` 与 `while` 每次求值单个比较（`==`、`!=`、`<`、`<=`）；`while` 在每轮迭代前重新求值，允许零次迭代。
   - 代码块内声明的绑定作用域限于该块（循环体每轮新建）；退出作用域时释放局部引用，并销毁局部所有者（使其仍存活的借用失效）。
   - 数组下标越界立即终止当次执行，不进入未定义行为。

---

## Surface Syntax and AST

程序在 Python 中由 [lab_ast.py](../frontend/lab_ast.py) 的数据类构造。下表以 `I = IntType()` 简记整数类型：

| 概念 | 表面语法（[pretty.py](../frontend/pretty.py) / [language.bnf](../frontend/language.bnf)） | Python AST（`frontend.lab_ast`） |
|---|---|---|
| 整数与二元组 | `int`, `pair<int, int>` | `I`, `Pair(I, I)` |
| 数组 | `int[4]`, `array<pair<int, int>, 4>`, `array<int[4], 2>` | `Array(I, 4)`, `Array(Pair(I, I), 4)`, `Array(Array(I, 4), 2)` |
| 所有权 / 引用 | `own int`, `&'a mut int[4]` | `Own(I)`, `MutRef("a", Array(I, 4))` |
| 位置投影 | `x`, `*r`, `(*r).0`, `a[i]` | `Var("x")`, `Deref(r)`, `Field(Deref(r), 0)`, `Index(a, i)` |
| 借用与再借用 | `&mut a[i]`, `reborrow(*p, Pair(Ready(), Empty))` | `Borrow(Index(a, i))`, `Reborrow(Deref(p), PairNode(Ready(), Empty()))` |
| 语句 | `let mut a = input;`, `a[i] = 40;`, `f(x, y);` | `Let("a", Var("input"), mutable=True)`, `Assign(Index(a, i), 40)`, `Call("f", (x, y))` |
| 控制流 | `if i < k { ... } else { ... }`, `while i < n { ... }` | `If(Compare("<", i, k), (...), (...))`, `While(Compare("<", i, n), (...), invariant=...)` |

可通过 `format_program` 将任意 Python AST 渲染为可读表面语法：

```python
from demo import take_at
from frontend.pretty import format_program

print(format_program(take_at()))
```

---

## Permission Views

函数签名的参数与返回值，以及 `Reborrow` 和 `LoopInvariant`，都可附加一个权限视图 `Node`（省略时默认为 `Full()`）：

| `Node` 构造器 | 表面语法 | 含义 |
|---|---|---|
| `Full()` | `Full`（默认可省） | 要求整棵子树所有叶子及数组头全部就绪 |
| `Empty()` | `Empty` | 零权限需求：可由任意子树满足，接收方不获得该子树的可用权限 |
| `Ready(name=None)` | `Ready()` / `Ready(x)` | 要求整数叶子就绪；给出 `name` 时将该整数绑定为契约逻辑变量供纯条件引用 |
| `PairNode(P, Q)` | `Pair(P, Q)` | 递归描述 `pair` 的左、右子需求；右侧可引用左侧绑定的逻辑变量 |
| `At(k, P, header=False)` | `At(k, P[, header])` | 要求界内元素 `k` 满足 `P`（可选要求数组头，可调用 `len`） |
| `Arr(h, P, header=False, length=None)` | `Arr(h ↦ P[, header][, length = n])` | 对每个界内下标 `h` 递归描述需求 `P`；内部 `Ready("xs")` 绑定为可索引的数组逻辑变量 `xs[h]` |
| `When(test, yes, no=Empty())` | `if test then yes else no` | 按纯比较 `test` 条件选择视图，常与 `Arr` 配合描述前缀、后缀或区间权限 |

例如，对 `pair<int, int>` 只交付左字段的签名写作 `own pair<int, int> ~ Pair(Ready(), Empty)`，对应 AST 为 `Own(pair_type, need=PairNode(Ready(), Empty()))`。

### 数组前缀视图（`Arr` + `When`）

```python
from frontend.lab_ast import Arr, Array, Compare, IntType, Own, Ready, Var, When

# 仅要求 a[0]、a[1] 就绪，将其绑定为数组逻辑变量 xs，同时绑定数组长度为 n
prefix = Own(
    Array(IntType(), 4),
    need=Arr("h", When(Compare("<", Var("h"), 2), Ready("xs")), length="n"),
)
```

在契约谓词中，`xs[0]` 与 `xs[1]` 已定义；直接引用未获准的 `xs[2]` 会因逻辑变量未定义而失败。嵌套数组的逻辑变量按层索引（如 `grid[i][j]`）。

### 同一视图内的跨下标逻辑变量依赖

在 `Arr` 内部，右侧子需求可跨下标读取左侧在其他元素上已绑定的逻辑变量。例如，对 `array<pair<int, int>, 2>`：

```text
Arr(h ↦ Pair(
    Ready(xs),
    if xs[1] == 0 then Ready() else Empty
))
```

- 先沿所有界内下标收集每个元素的 `.0` 形成数组逻辑变量 `xs`；
- 再检查 `xs[1] == 0`：若成立，则交付两个元素的 `.1`，否则右字段无权限；
- 若左侧仅在 `h == 0` 时绑定 `xs[0]`，则右侧读取 `xs[1]` 会触发未定义逻辑变量错误。

---

## Function Contracts and Loop Invariants

`main` 与 `extern` 共用同一套 `Signature(lifetimes, params, result, requires, ensures)`：

- **调用方义务**：在调用点保证全部实参满足声明的 `Node` 权限视图以及 `requires` 前件；
- **被调方契约**：`main` 函数体在入口假定形参视图与 `requires` 成立，在 `return` 处须满足返回值视图、返回引用生命周期约束与 `ensures` 后件；
- **外部函数（`extern`）**：无函数体，其行为仅由签名契约刻画——调用方假定它只通过传入的引用权限修改调用方内存，并在返回时履行返回值视图与 `ensures` 后件。

### 示例：`take_at`

```python
from frontend.lab_ast import (
    Array, At, Compare, Extern, IntType, Own, Param, Ready, Signature, Var,
)

k, x, y = map(Var, ("k", "x", "y"))
take_at_extern = Extern(
    "take_at",
    Signature(
        lifetimes=(),
        params=(
            Param("i", Own(IntType(), need=Ready("k"))),
            Param("a", Own(Array(IntType(), 4), need=At(k, Ready("x")))),
        ),
        result=Own(IntType(), need=Ready("y")),
        requires=(Compare("<=", 0, k), Compare("<", k, 4)),
        ensures=(Compare("==", y, x),),
    ),
)
```

对应的表面语法为：

```rust
extern take_at: fn(
    i: own int ~ Ready(k),
    a: own int[4] ~ At(k, Ready(x))
) -> own int ~ Ready(y)
    requires 0 <= k, k < 4
    ensures y == x;
```

### 区间量词谓词（`ForAllIndex`）

`ForAllIndex(index, lower, upper, body)` 表示区间 `[lower, upper)` 上的全称量化谓词：

```python
from frontend.lab_ast import Compare, ForAllIndex, Index, Var

h = Var("h")
preserve_suffix = ForAllIndex(
    "h", 1, 4,
    Compare("==", Index(Var("after"), h), Index(Var("before"), h)),
)
# 表面语法：forall h in [1, 4). after[h] == before[h]
```

被比较的每个逻辑变量都须在量化区间内有定义（由参数与结果的 `Node` 视图保证）。

### 外部函数返回可变引用的契约语义

当 `extern` 声明返回 `&'a mut T` 时：

1. 返回引用必须源自某个生命周期同为 `'a` 的输入引用参数中，类型兼容且实际交付的权限足以满足结果视图的子位置（可以来自不同实参、pair 字段或某个界内数组元素）；
2. 调用方须保证至少存在一个满足上述条件的合法候选子位置；
3. 返回引用的全部权限与借用来源非确定性地整体来自同一个候选子位置（不能把不同实参或不同元素的权限拼装成一个返回引用）；
4. 返回引用中可被外部函数改写的整数在调用返回后视为新的未知值，仅受 `ensures` 后件约束。

### 可选循环不变量（`LoopInvariant`）

`While` 语句支持附加可选的 `LoopInvariant(slots, conditions)`，用同样的 `Node` 视图与纯谓词显式描述循环头需保持的权限和值关系：

```python
from frontend.lab_ast import Arr, Compare, LoopInvariant, Ready, Var, When, While

p, h = Var("p"), Var("h")
inv = LoopInvariant(
    slots=(
        ("i", Ready("p")),
        ("a", Arr("h", When(Compare("<=", p, h), Ready()))),
    ),
    conditions=(Compare("<=", 0, p), Compare("<=", p, 4)),
)
# 表面语法：
# while i < 4 invariant(i ~ Ready(p), a ~ Arr(h ↦ if p <= h then Ready() else Empty)) where 0 <= p, p <= 4 { ... }
```

更多高级契约与循环不变量用例见 [test_refined_contracts.py](../tests/test_refined_contracts.py)。
