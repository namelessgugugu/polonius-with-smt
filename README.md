# Polonius with SMT

`polonius-with-smt` 是一个面向软件分析课程的自选实验项目。我们在 Python 中构建了一个仿 Rust 的小语言，并实现了基于符号执行与 SMT Solver 的前向 $\Gamma$ Borrow Checker，旨在让借用安全性依赖数值与条件关系的程序也能通过检查，并为此统一支持路径敏感性、数组部分借用与过程间部分所有权。

我们实现并对比了经典 Polonius 算法，并用一套独立的具体解释器进行 Soundness Check。

> 面向课程评阅的完整单篇项目报告见 [REPORT.md](REPORT.md)。

---

## Motivation

经典的 Polonius 算法采用数据流分析，追踪每个引用可能包含的借用（loan），检测是否存在违背 Rust 借用规则的情况（例如，同一所有权被多次借出，或在被借出的 loan 尚未返还时修改其内容）。该方法的精度比 Rust 曾经采用的 NLL 更高，但本质上仍是**数值无关**的——许多在逻辑上完全安全的程序，其借用安全性依赖于分支条件、变量取值或数组下标之间的数值关系，因此会被经典检查器保守拒绝。

当借用检查器误报时，用户为了得到可通过检查的代码，往往只能采取以下两类措施：

1. 寻找 Workaround，有时需要引入额外运行时检查，带来不必要的代码可读性和效率的降低；
2. 使用 `unsafe` code 与裸指针绕过静态检查，若代码不慎引入 bug，则可能引入 UB。

我们的出发点是**借助 SMT Solver 让借用安全性依赖数值与条件关系的程序也能通过检查**。沿着这一目标，仅加入数值约束并不够，检查器还需要三项相互配合的能力：

1. **路径敏感性**：数值条件来自 `if` 分支与赋值；如果在控制流合并处粗暴合并抽象值，就会丢失分支条件与引用指向之间的路径关联。
2. **数组部分借用**：如果借用粒度仍停留在整个数组 `a`，即便求解器知道 `i != j`，也无从表达“只借出 `a[i]`、保留 `a[j]`”。
3. **过程间部分所有权（与契约）**：一旦逻辑封装进函数调用，如果签名只能按整个对象描述权限，就难以跨函数边界保留“只借出 `pair.0` 或数组第 `k` 个元素”的数值视图。

---

## Examples

假设用户编写了如下程序：

```rust
extern element: for<'a> fn(
    index: own int,
    view: &'a mut int[4]
) -> &'a mut int;

fn main<'b>(
    a: &'b mut int[4],
    i: own int,
    j: own int
) -> void {
    if i != j {
        let view_i = &mut *a;
        let pi = element(i, view_i);

        let view_j = &mut *a;
        let pj = element(j, view_j);

        *pi = 10;
        *pj = 20;
    }
    return;
}
```

`element` 函数从一个数组的引用提取特定下标的引用，这里 `view` 和返回值使用相同的 `'a` 的含义是返回引用的 loan 集合不应超过 `view`。

`main` 尝试从输入 `a` 获得两个不同下标处的引用（通过两次将引用再次借出的 reborrow），并使用它们。

然而，该程序无法通过 Polonius 的检查，因为：

1. 两次 reborrow 都尝试借出完整的 `a` 指向的内容，导致它们无法同时存活；
2. 仅从 `element` 的类型签名，无法得知其实际功能为借出特定下标。

我们的方法通过 1) 给 `element` 编写更精细的签名（即函数契约），2) 在 reborrow 时只借出部分所有权解决：

```rust
extern element: for<'a> fn(
    index: own int ~ Ready(k),
    view: &'a mut int[4] ~ At(k, Ready())
) -> &'a mut int;

fn main(input: own int[4], i: own int ~ Ready(i0), j: own int ~ Ready(j0)) -> void
    requires 0 <= i0, i0 < 4, 0 <= j0, j0 < 4, i0 != j0
{
    let mut a = input;
    let whole = &mut a;

    let view_i = reborrow(*whole, At(i, Ready()));
    let pi = element(i, view_i);

    let view_j = reborrow(*whole, At(j, Ready()));
    let pj = element(j, view_j);

    *pi = 10;
    *pj = 20;
    return;
}
```

`~` 后的内容，和 reborrow 的第二个参数指定了所需要的所有权视图，`main` 里的 `requires` 给出了调用该函数须满足的前提条件，若放到 `extern` 中，则在调用函数时须确保满足条件。

---

## Design Overview

1. **符号状态 $\Gamma = (\text{slots}, \phi)$**：每个可达 CFG 程序点维护一份从变量（以及临时表达式）到权限树的映射 `slots`，以及它们共享的路径约束公式 `phi`。
2. **类型导向的递归 SMT 权限树**：
   ```text
   Slot(int)       = Empty(cause) | Ready(value, W, p) | Lent(J, W, p, q)
   Slot(pair<A,B>) = Empty(cause) | Pair(Slot(A), Slot(B))
   Slot(array<A>)  = Empty(cause) | Arr(length, header, Array(Int, Slot(A)))
   ```
   - $J$（借用者集合）：记录在父节点/所有者叶子上，表示“当前是哪些 loan 对应我的借用”。
   - $W$（依赖集合）：记录在引用叶子上，表示“我这个引用依赖哪些 loan（含祖先与本次借用）”。
   - $p, q$（预言变量 / prophecy variable）：引用叶子携带结束时归还给借出方的最终值 $p$；再借出时保留 $p$ 并引入新鲜预言 $q$ 表示子引用将归还的值，权限回收后父节点直接以 $q$ 恢复当前值，用于后续分支、数组下标与函数后件推理。
   - 数组使用 SMT `Array(Int, Slot(A))` 建模，**SMT sort 数量仅由类型深度决定，与数组长度无关**。
3. **访问失效 + 延迟报错**：访问所有者或父引用时，收集被访问叶子上的 $J$，所有 $W$ 与之相交的引用叶子先在 $\phi$ 中结算其预言等式再变为 `Empty(cause)`，父叶则按预言 $q$ 恢复就绪；当后续程序尝试使用该失效引用时报错。
4. **合流与循环**：
   - 分支合流使用一个 Fresh 的 Boolean 选择器 `ite(choice, ...)` 合并所有 $\text{slots}$ 与 $\phi$，完整保留不同变量之间、$\text{slots}$ 状态与路径条件之间的相关性。
   - 循环开头构造有限候选谓词集合，对入口和回边反复过滤以求取归纳不动点，并支持可选的显式 `LoopInvariant`。

> 完整机制（借用/回收/清理 $W$ 规则、分步状态推演、循环候选与已知语义边界）请参阅 [核心设计详解](docs/design.md)。

---

## Validation and Evaluation

我们在 `experiments/` 中实现了一套完全独立于静态分析器的具体执行解释器（为每次动态借用分配唯一 tag，在每个内存单元维护引用栈）。每个程序在给定输入下按配套的外部实现各运行一次。117 个程序合计 389 次具体执行。

| 实验组 | 程序数 | 具体执行组合数 | $\Gamma$ 接受且执行触发 `Violation` 的组合数 |
|---|---:|---:|---:|
| 核心 `int` / `pair` | 72 | 141 | **0** |
| 数组 `array` | 26 | 157 | **0** |
| 外部函数 `extern` | 19 | 91 | **0** |
| **合计** | **117** | **389** | **0** |

`Violation` 表示具体解释器在被测程序中发现借用、移动、权限、类型、返回生命周期或函数契约错误。

此外，在 57 个基线测试程序上，Python Naive 求解器与官方 Rust Polonius CLI 使用相同的输入事实，六张输出关系表逐元组一致。

> 更详细的实验说明与结果分析参阅 [实验与验证说明](docs/evaluation.md)。

---

## Quick Start

### 环境准备

本项目使用 Python 3.14 与 `z3-solver`（见 [requirements.txt](requirements.txt)）。若需重建虚拟环境，在 `polonius-with-smt/` 目录下执行：

```powershell
python -m venv .venv
.\.venv\Scripts\python.exe -m pip install -r requirements.txt
```

### 运行内置 demo

使用 `demo` 模块运行单个示例，加上 `--show-code` 可以同时打印程序的可读表面语法，加上 `--list` 查看全部 17 个内置用例：

```powershell
# 查看全部内置示例
.\.venv\Scripts\python.exe -m demo --list

# 查看代码并运行 refined 检查器（默认引擎）
.\.venv\Scripts\python.exe -m demo branch --show-code
.\.venv\Scripts\python.exe -m demo prophecy --show-code
.\.venv\Scripts\python.exe -m demo prophecy-conflict --show-code
.\.venv\Scripts\python.exe -m demo array --show-code
.\.venv\Scripts\python.exe -m demo equal-index --show-code
.\.venv\Scripts\python.exe -m demo reborrow-snapshot --show-code
.\.venv\Scripts\python.exe -m demo partial-reborrow --show-code
.\.venv\Scripts\python.exe -m demo take-at --show-code

# 用 Polonius Naive 基线对比同一程序
.\.venv\Scripts\python.exe -m demo array --engine baseline
.\.venv\Scripts\python.exe -m demo branch --engine baseline
```

### 运行测试与批量对照实验

```powershell
# 全部单元测试与 AST doctest
.\.venv\Scripts\python.exe -m unittest discover -s tests -v
.\.venv\Scripts\python.exe -m doctest frontend/lab_ast.py

# 全套 117 个程序 × 具体执行 Oracle 对照实验
.\.venv\Scripts\python.exe -m experiments.borrow_check
.\.venv\Scripts\python.exe -m experiments.borrow_check --group array
.\.venv\Scripts\python.exe -m experiments.borrow_check --case extern-choose-write-0
```

### 在 Python 中编程调用

```python
from demo import affine
from frontend.lab_ast import Compare, Var
from state_analysis import analyze

result = analyze(affine())
point = result.point_at("body[3]", "write")
assert result.accepted
assert result.slot_at(point, "x").status == "dagger"   # Lent / †int
assert result.slot_at(point, "x").blocked_by == {"L0"} # 父叶上的直接借用者 J
assert result.loans_at(point, "s") == {"L0"}           # 引用叶上的依赖集 W
end = result.point_at("return", "exit_value")
assert result.proves_at(end, Compare("==", Var("y"), 6))  # *s = 6 后移动 x 得到 y
```

---

## Documentation

| 文档 | 内容简介 |
|---|---|
| [项目报告（REPORT.md）](REPORT.md) | 面向课程评阅的自包含单篇报告（动机、示例推演、设计、评测、相关工作与总结） |
| [系统架构与代码导读](docs/architecture.md) | 端到端数据流图、`state_analysis` 内部流水线、模块职责表与源码阅读顺序 |
| [核心设计详解](docs/design.md) | 状态 $\Gamma$、SMT 权限树与预言变量、借用/失效/回收/清理规则、守卫合流、循环头与已知边界 |
| [语言与契约手册](docs/language-and-contracts.md) | 小语言语义、表面语法与 AST 对照、权限视图节点（`Node`）及函数契约写法 |
| [实验与验证说明](docs/evaluation.md) | 具体执行 Oracle 设计、三组批量实验数据解读、官方 Polonius CLI 差分测试复现 |
| [语言正式文法（BNF）](frontend/language.bnf) | 小语言 v0.6 的完整语法与语义约定 |
