# 语言语义与契约编写手册

`polonius-with-smt` 定义了一个仿 Rust 的仿射核心小语言（正式文法见 [language.bnf](../frontend/language.bnf)）。程序在 Python 中以 [lab_ast.py](../frontend/lab_ast.py) 的数据类构造，可通过 [pretty.py](../frontend/pretty.py) 渲染为可读的类 Rust 表面语法。

---

## 1. 语言核心语义

1. **全程仿射所有权（Affine Ownership）**：
   - 包括 `int` 在内的所有值都遵循仿射语义：在值上下文中引用变量名会**移动（move）**整个绑定，源槽变为 `Empty`。
   - `let x = ...;` 绑定不可重新赋值；`let mut x = ...;` 允许用同类型新值覆盖或整块回填缺失子树。
   - 赋值先求右侧，加减在值上下文中从左到右消费操作数，因此 `i = i + 1;` 可以在同一条语句中合法回填 `i`。
2. **拥有上下文 vs 观察上下文**：
   - **拥有上下文**（`let` / 赋值右侧、函数实参、`return`）：消费绑定。
   - **观察上下文**（`if`/`while` 条件、数组下标 `a[term]`、`len(a)`）：只读观察整数或长度，不移动绑定，可重复读取同一位置。
3. **数据类型与引用限制**：
   - 数据类型包括整数 `int`、二元组 `pair<A, B>` 和定长数组 `array<T, N>`。数组长度是非负整数，元素类型可以递归包含二元组或数组。前向 $\Gamma$ 检查器与具体解释器支持这些组合，Naive 基线的数组元素类型限于 `int`。
   - 普通数据内部不能存放引用；引用只能作为顶层绑定或函数参数/返回值出现（`&'a mut T`）。
   - 数组下标越界会终止当次执行（静态检查中表现为在后续路径条件 `phi` 中约束下标界内）。
4. **控制流与作用域**：
   - `if` 与 `while` 每次判断单个比较（`==`, `!=`, `<`, `<=`）；嵌套 `if` 自动累积多条路径条件。
   - 代码块内部声明的绑定作用域限于该块；退出作用域时自动执行 `DropSlots`，撤销尚未释放的局部借用或释放局部引用。

---

## 2. 表面语法与 Python AST 对照

所有数组都用 `Array(element, length)` 构造。类型匹配会逐层比较元素类型和长度。下表用 `I = IntType()` 表示整数类型。

| 概念 | 表面语法（`pretty.py` / `language.bnf`） | Python AST（`frontend.lab_ast`） |
|---|---|---|
| 整数与二元组 | `int`, `pair<int, int>` | `I`, `Pair(I, I)` |
| 数组 | `int[4]`, `array<pair<int, int>, 4>`, `array<int[4], 2>` | `Array(I, 4)`, `Array(Pair(I, I), 4)`, `Array(Array(I, 4), 2)` |
| 所有权 / 引用 | `own int`, `&'a mut int[4]` | `Own(I)`, `MutRef("a", Array(I, 4))` |
| 位置投影 | `x`, `*r`, `(*r).0`, `a[i]` | `Var("x")`, `Deref(r)`, `Field(Deref(r), 0)`, `Index(a, i)` |
| 借用与再借用 | `&mut a[i]`, `reborrow(*p, Pair(Ready(), Empty))` | `Borrow(Index(a, i))`, `Reborrow(Deref(p), PairNode(Ready(), Empty()))` |
| 语句 | `let mut a = input;`, `a[i] = 40;`, `f(x, y);` | `Let("a", Var("input"), mutable=True)`, `Assign(Index(a, i), 40)`, `Call("f", (x, y))` |
| 控制流 | `if i < k { ... } else { ... }`, `while i < n { ... }` | `If(Compare("<", i, k), (...), (...))`, `While(Compare("<", i, n), (...), invariant=...)` |

用 `format_program` 随时将任意 Python AST 打印为表面语法：

```python
from demo import take_at
from frontend.pretty import format_program

print(format_program(take_at()))
```

---

## 3. 权限视图节点（`Node`）

函数签名中的每个参数、返回值以及 `Reborrow` / `LoopInvariant` 都可以附加一个权限需求 `Node`（省略时默认为 `Full()`）：

| `Node` 构造器 | 表面语法 | 含义 |
|---|---|---|
| `Full()` | `Full`（默认可省） | 要求整棵子树所有叶子及数组头全部就绪 |
| `Empty()` | `Empty` | 零权限需求：可由任意子树满足，接收方得到 `Empty` 槽 |
| `Ready(name=None)` | `Ready()` / `Ready(x)` | 要求整数叶子就绪；提供 `name` 时捕获该整数快照供纯条件引用 |
| `PairNode(P, Q)` | `Pair(P, Q)` | 递归描述 `pair` 的左、右子需求；右侧可引用左侧捕获的快照 |
| `At(k, P, header=False)` | `At(k, P[, header])` | 要求界内元素 `k` 满足 `P`，可额外要求数组头。单独使用 `At(k, Ready(x))` 得到标量 `x`，嵌在 `Arr` 内时按外层下标绑定 `x` |
| `Arr(h, P, header=False, length=None)` | `Arr(h ↦ P[, header][, length = n])` | 对每个界内下标 `h` 递归描述需求 `P`；内部 `Ready("xs")` 绑定为可下标索引的数组快照 `xs[h]` |
| `When(test, yes, no=Empty())` | `if test then yes else no` | 根据纯比较 `test` 条件选择需求，常与 `Arr` 配合描述前缀/后缀/区间权限 |

对 `pair<int, int>`，只交付左字段的签名写作 `own pair<int, int> ~ Pair(Ready(), Empty)`。对应的 AST 是 `Own(pair_type, need=PairNode(Ready(), Empty()))`。

### 示例：用 `Arr` + `When` 描述数组前缀权限

```python
from frontend.lab_ast import Arr, Array, Compare, IntType, Own, Ready, Var, When

# 仅要求数组前两个元素 a[0], a[1] 就绪，并将其快照绑定为 xs，同时绑定数组长度为 n
prefix = Own(
    Array(IntType(), 4),
    need=Arr("h", When(Compare("<", Var("h"), 2), Ready("xs")), length="n"),
)
```

在契约谓词中，`xs[0]` 与 `xs[1]` 已定义，可以自由参与比较；若直接引用未获准的 `xs[2]`，静态检查会因快照未定义而拒绝。嵌套数组的快照按层依次索引（例如 `grid[i][j]`）。

### 进阶：同一视图内的跨下标快照依赖

在 `Arr` 内部，右侧子需求不仅可以读取当前下标 `h` 捕获的值，也可以跨下标读取左侧在其他元素上已捕获的快照。例如，对长度为 2 的二元组数组 `array<pair<int, int>, 2>`：

```text
Arr(h ↦ Pair(
    Ready(xs),
    if xs[1] == 0 then Ready() else Empty
))
```

- 视图会先沿所有界内下标收集每个元素的左字段（`.0`）形成数组快照 `xs`；
- 随后右侧检查 `xs[1] == 0`：若成立，则交付两个元素的右字段（`.1`），否则右字段为 `Empty`；
- 如果左侧改为仅在 `h == 0` 时捕获 `xs[0]`，那么右侧引用 `xs[1]` 就会触发“未定义快照”错误。

---

## 4. 给 `main` 与 `extern` 编写契约

`main` 和 `extern` 共用同一套 `Signature(lifetimes, params, result, requires, ensures)`：

- **调用方义务**：在调用点证明所有实参满足声明的 `Node` 权限需求以及 `requires` 前件；
- **被调方视图**：检查 `main` 函数体时从入口权限需求与 `requires` 出发，在 `return` 处检查返回值权限、返回引用生命周期来源以及 `ensures` 后件；
- **外部函数（`extern`）**：没有函数体，调用方假定其遵守签名契约，并在调用返回后将 `ensures` 并入路径约束 `phi`。

### 完整示例：`take_at`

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

渲染后的表面语法为：

```rust
extern take_at: fn(
    i: own int ~ Ready(k),
    a: own int[4] ~ At(k, Ready(x))
) -> own int ~ Ready(y)
    requires 0 <= k, k < 4
    ensures y == x;
```

### 量词后件与区间保值（`ForAllIndex`）

当需要描述整段数组的值关系时，可以使用 `ForAllIndex(index, lower, upper, body)` 表示区间 `[lower, upper)` 上的全称量化谓词：

```python
from frontend.lab_ast import Compare, ForAllIndex, Index, Var

h = Var("h")
preserve_suffix = ForAllIndex(
    "h", 1, 4,
    Compare("==", Index(Var("after"), h), Index(Var("before"), h)),
)
# 表面语法：forall h in [1, 4). after[h] == before[h]
```

检查器要求被比较的每个快照在量化区间内的任意下标处均已定义（由参数与结果的 `Node` 视图保证）。

### 外部函数返回可变引用的语义

当 `extern` 声明返回 `&'a mut T` 时（实现见 [transfer.py](../state_analysis/transfer.py) 中的 `opaque_source` 与 [contracts.py](../state_analysis/contracts.py) 中的 `possible_sources`）：

1. 检查器枚举所有生命周期同为 `'a` 的输入引用参数中，类型兼容且实际交付权限足以提供结果视图的子位置（可以来自不同实参、pair 字段或动态选择的数组元素）；
2. 调用方必须证明至少存在一个合法的候选子位置；
3. 返回值的所有权限与 $W$ 集合**非确定性地整体来自同一个候选子位置**；
4. 返回引用中可被外部函数改写的整数叶子会被赋予新鲜未知值，随后再受 `ensures` 后件约束。

更多高级契约与循环不变量示例见 [test_refined_contracts.py](../tests/test_refined_contracts.py)。
