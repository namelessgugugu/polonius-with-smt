# Language and Contracts

`polonius-with-smt` 定义了一个仿 Rust 的仿射核心小语言（完整文法见 [language.bnf](../frontend/language.bnf)）。程序在 Python 中以 [lab_ast.py](../frontend/lab_ast.py) 的数据类构造，可通过 [pretty.py](../frontend/pretty.py) 渲染为类 Rust 表面语法。

---

## Core Semantics

1. **全程仿射所有权（Affine Ownership）**：
   - 包括 `int` 在内的所有值均遵循仿射语义：在值上下文中引用变量会**移动（move）**整个变量，原位置变为 `Empty`。
   - `let x = ...;` 不可重新赋值；`let mut x = ...;` 可用同类型新值覆盖或整块回填缺失子树。
   - 赋值先求右侧，值上下文中的加减从左到右消费操作数，因此 `i = i + 1;` 可在一次赋值中合法回填 `i`。
2. **拥有上下文 vs 观察上下文**：
   - **拥有上下文**（`let` / 赋值右侧、函数实参、`return`）：消费变量。
   - **观察上下文**（`if`/`while` 条件、数组下标 `a[term]`、`len(a)`）：只读观察整数或长度，不移动变量，可重复读取。
3. **数据类型与引用限制**：
   - 数据类型包括整数 `int`、二元组 `pair<A, B>` 和定长数组 `array<T, N>`（长度非负，元素类型可递归嵌套）。前向 $\Gamma$ 检查器与具体解释器支持全部嵌套组合；Naive 基线的数组元素类型限于 `int`。
   - 普通数据内部不能存放引用；可变引用 `&'a mut T` 只能作为顶层绑定或函数参数/返回值。
   - 数组下标越界会终止当次执行（静态检查中表现为在后续路径约束 $\phi$ 中加入界内条件）。
4. **控制流与作用域**：
   - `if` 与 `while` 每次判断单个比较（`==`, `!=`, `<`, `<=`）；嵌套 `if` 累积多条路径条件。
   - 块内声明的变量作用域限于该块；退出作用域时执行 `DropSlots`，撤销局部所有者上的未释放借用或释放局部引用。

---

## Surface Syntax and AST

所有数组均由 `Array(element, length)` 构造，类型匹配逐层比较元素类型与长度。下表以 `I = IntType()` 简记整数类型。

| 概念 | 表面语法（`pretty.py` / `language.bnf`） | Python AST（`frontend.lab_ast`） |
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

函数签名中的参数、返回值以及 `Reborrow` / `LoopInvariant` 均可附加一个权限视图 `Node`（省略时默认为 `Full()`）：

| `Node` 构造器 | 表面语法 | 含义 |
|---|---|---|
| `Full()` | `Full`（默认可省） | 要求整棵子树所有叶子及数组头全部就绪 |
| `Empty()` | `Empty` | 零权限需求：可由任意子树满足，接收方得到 `Empty` |
| `Ready(name=None)` | `Ready()` / `Ready(x)` | 要求整数叶子就绪；给出 `name` 时将该整数绑定为契约逻辑变量供纯条件引用 |
| `PairNode(P, Q)` | `Pair(P, Q)` | 递归描述 `pair` 的左、右子需求；右侧可引用左侧绑定的逻辑变量 |
| `At(k, P, header=False)` | `At(k, P[, header])` | 要求界内元素 `k` 满足 `P`（可选要求数组头）；单独使用时绑定标量逻辑变量，嵌在 `Arr` 内时按外层下标绑定 |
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
- 再检查 `xs[1] == 0`：若成立，则交付两个元素的 `.1`，否则为 `Empty`；
- 若左侧仅在 `h == 0` 时绑定 `xs[0]`，则右侧读取 `xs[1]` 会触发未定义逻辑变量错误。

---

## Function Contracts

`main` 与 `extern` 共用同一套 `Signature(lifetimes, params, result, requires, ensures)`：

- **调用方义务**：在调用点证明所有实参满足声明的 `Node` 视图以及 `requires` 前件；
- **被调方视图**：检查 `main` 时从入口视图与 `requires` 出发，在 `return` 处检查返回值权限、返回引用生命周期及 `ensures` 后件；
- **外部函数（`extern`）**：无函数体，调用方假定其遵守契约，并在返回后将 `ensures` 并入路径约束 $\phi$。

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

### 区间量词后件（`ForAllIndex`）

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

### 外部函数返回可变引用

当 `extern` 返回 `&'a mut T` 时（实现见 [transfer.py](../state_analysis/transfer.py) 的 `opaque_source` 与 [contracts.py](../state_analysis/contracts.py) 的 `possible_sources`）：

1. 枚举所有生命周期同为 `'a` 的输入引用参数中，类型兼容且交付权限足以满足结果视图的子位置（可来自不同实参、pair 字段或动态数组元素）；
2. 调用方须证明至少存在一个合法候选子位置；
3. 返回值的全部权限与 $W$ 集合非确定性地整体来自同一个候选子位置；
4. 返回引用中可被外部函数改写的整数叶子获得新鲜未知值，再受 `ensures` 约束。

更多契约与循环不变量用例见 [test_refined_contracts.py](../tests/test_refined_contracts.py)。
