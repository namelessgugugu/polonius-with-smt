# Polonius-Lab：基于前向符号状态 Γ 与 SMT 的精化借用检查器

`polonius-lab` 是一个面向软件分析课程的自选实验项目。我们在一个仿 Rust 的仿射小语言上实现了两套独立的静态借用检查器，并配备了一套独立的具体解释器作为健全性对照（Soundness Oracle）：

- **`state_analysis`（本项目核心，`refined` 引擎）**：在 CFG 上执行**前向符号状态不动点分析**，以类型导向的 SMT 权限树建模借用权限、值谓词、数组下标与函数契约，由 Z3 求解路径可行性与借用合法性。
- **`baseline`（基线对照，`baseline` 引擎）**：在同一语言的核心整值片段上实现完整的 **Polonius Naive** 关系求解器，并与官方 Rust Polonius CLI 完成逐元组差分对齐。
- **`experiments`（独立验证）**：直接解释执行源 AST 的动态借用解释器，通过 113 个程序、381 组输入与外部函数实现组合检验静态分析的健全性与精度。

---

## 为什么做这个项目？

经典的 Polonius（Naive）借用检查通过**反向 liveness 分析 + 路径不敏感的集合关系（Datalog）**追踪每个引用可能包含的借用（loan）。这套设计对常规借用非常有效，但在以下三类常见场景中会出现保守误报或无法表达：

1. **路径敏感与借用快照**：无法利用分支条件之间的关系，也难以区分父引用条件重绑定后子引用保留的“创建时快照”。
2. **数组下标与值关系**：传统借用检查器通常把 `a[i]` 与 `a[j]` 粗粒度地合并为对整个数组 `a` 的借用，无法利用 `i < k <= j` 这样的算术关系证明两次借用互不相交。
3. **细粒度部分所有权与函数契约**：过程间调用往往只能按整个对象签名，难以表达“仅借出 pair 左字段”或“仅交付数组第 `k` 个元素并保证返回值等于其入口值”。

`polonius-lab` 探索了一条不同的技术路线：**不依赖反向 liveness，改为在 CFG 上前向传播符号状态 $\Gamma = (\text{slots}, \phi)$**，借助 Z3 在同一逻辑框架内统一处理借用权限、路径条件、数组元素隔离和前后置契约。

---

## 三个直观例子

以下示例均由项目内置的 AST Pretty-Printer（`frontend/pretty.py`）从实际测试用例渲染生成，可直接通过命令行运行观察结果。

### 1. 路径敏感与条件重绑定（`branch` / `reborrow-snapshot`）

```rust
fn main(b: own int) -> void {
    let mut x = 0;
    let mut y = 0;
    let mut r = &mut y;
    if b != 0 {
        r = &mut x;
    }
    if b != 0 {
        y = 1;
    } else {
        x = 1;
    }
    *r = 2;
    return;
}
```

- **Polonius Naive**：拒绝。合流后认为 `r` 同时可能指向 `x` 或 `y`，因此第二个 `if` 的两个分支都被判为可能撤销 `r`。
- **前向 $\Gamma$**：接受。分支合流保留 `r` 与条件 `b != 0` 的相关性，在第二个 `if` 中证明写 `y` 时 `r` 必指 `x`，写 `x` 时 `r` 必指 `y`。
- 类似地，在 `reborrow-snapshot` 中，`s = &mut *r` 创建后若 `r` 在分支里改指 `y`，$\Gamma$ 仍知道 `s` 的来源快照始终是 `x`，因此允许在 `y = 2` 之后继续使用 `*s`。

### 2. 利用算术关系同时借用同一数组的两个元素（`array` vs `equal-index`）

```rust
extern keep: for<'a> fn(p: &'a mut int) -> &'a mut int;

fn main(input: own int[4], i: own int, k: own int, j: own int) -> void {
    let mut a = input;
    if 0 <= i {
        if i < k {
            if k <= j {
                if j < len(a) {
                    let p = &mut a[i];
                    let u = keep(p);
                    let q = &mut a[j];
                    *u = 1;
                    *q = 2;
                }
            }
        }
    }
    return;
}
```

- **Polonius Naive**：对 `array` 和 `equal-index` 均拒绝（无法区分不同数组下标）。
- **前向 $\Gamma$**：**接受 `array`**（由 `i < k` 与 `k <= j` 推出 `i != j`，从而 `a[i]` 与 `a[j]` 在 SMT 数组槽上互不干扰）；而将 `i < k` 改为 `i <= k`（`equal-index`）后，Z3 立即给出 `i == j` 的冲突可能并**准确拒绝**。

### 3. 部分字段再借用与值精化函数契约（`partial-reborrow` / `take-at`）

```rust
extern take_at: fn(
    i: own int ~ Ready(k),
    a: own int[4] ~ At(k, Ready(x))
) -> own int ~ Ready(y)
    requires 0 <= k, k < 4
    ensures y == x;

fn main(i: own int ~ Ready(k), input: own int[4]) -> own int ~ Ready(y)
    requires 0 <= k, k < 4
    ensures y == 40
{
    let mut a = input;
    a[i] = 40;
    let result = take_at(i, a);
    return result;
}
```

函数签名可以精细声明每个参数需要的权限视图（例如仅需第 `k` 个元素 `At(k, Ready(x))`，或仅再借用 pair 左字段 `Pair(Ready(), Empty)`）以及前后件谓词。调用方负责证明权限需求与 `requires`，被调方返回后调用方可利用 `ensures` 继续推理（上例成功证明 `main` 的返回值恒等于 `40`）。

---

## 核心思想速览

1. **符号状态 $\Gamma = (\text{slots}, \phi)$**：每个可达 CFG 程序点维护一份从绑定/临时槽到 Z3 项的映射 `slots`，以及所有槽共享的路径约束公式 `phi`。
2. **类型导向的递归 SMT 权限树**：
   ```text
   Slot(int)       = Empty(cause) | Ready(value, W) | Lent(J, W)
   Slot(pair<A,B>) = Empty(cause) | Pair(Slot(A), Slot(B))
   Slot(array<A>)  = Empty(cause) | Arr(length, header, Array(Int, Slot(A)))
   ```
   - **$J$（直接借用者集合）**：记录在父节点/所有者叶子上，表示“当前是谁直接借走了我”。
   - **$W$（依赖集合）**：记录在引用叶子上，表示“我这个引用依赖哪些 loan（含祖先与本次借用）”。
   - 数组使用 SMT `Array(Int, Slot(A))` 建模，**SMT sort 数量仅由类型深度决定，与数组长度无关**（即使长度为 100,000 也不展开）。
3. **访问失效 + 延迟报错**：访问所有者或父引用时，收集被访问叶子上的 $J$，所有 $W$ 与之相交的引用叶子即刻变为 `Empty(cause)`；只有当后续程序真正使用该失效引用时才报错。
4. **守卫合流与循环头抽象**：
   - 分支合流使用同一个新鲜布尔选择器 `ite(choice, ...)` 合并所有槽与 `phi`，完整保留不同变量之间、槽状态与路径条件之间的相关性。
   - 循环头构造有限候选谓词集合（由依赖切片自动收集整数阈值与关系守卫），对入口和回边反复过滤以求取归纳不动点，并支持可选的显式 `LoopInvariant`。

> 完整机制（借用/回收/清理 $W$ 规则、分步状态推演、循环候选与已知语义边界）请参阅 [核心设计详解](docs/design.md)。

---

## 验证与实验结果

我们在 `experiments/` 中实现了一套完全独立于静态分析器的**具体执行解释器**（为每次动态借用分配唯一 tag，在每个内存单元维护引用栈），并在 113 个程序、381 组输入与外部实现组合上进行系统检验：

| 实验组 | 程序数 | 具体执行组合数 | $\Gamma$ 放行的运行时违规（健全性反例） | 关键观察 |
|---|---:|---:|---:|---|
| 核心 `int` / `pair` | 70 | 137 | **0** | Naive 接受的 34 个程序全部被 $\Gamma$ 接受；$\Gamma$ 额外接受 `snapshot-y` |
| 数组 `array` | 24 | 153 | **0** | 覆盖下标分离、嵌套数组、整块回填、数组头权限与循环重签发 |
| 外部函数 `extern` | 19 | 91 | **0** | 12 份契约与多实现对照，包含负对照检验 Oracle 责任定位 |
| **合计** | **113** | **381** | **0** | 所有组合在步数预算内完成，无外部实现违约 |

此外，Python 实现的 Polonius Naive 求解器已通过差分测试与官方 Rust Polonius CLI 的六类输出逐元组比对一致。详见 [实验与验证说明](docs/evaluation.md)。

---

## 快速开始

### 环境准备

本项目使用 Python 3.14 与 `z3-solver`（见 [requirements.txt](requirements.txt)）。若需重建虚拟环境，在 `polonius-lab/` 目录下执行：

```powershell
python -m venv .venv
.\.venv\Scripts\python.exe -m pip install -r requirements.txt
```

### 运行内置示例

使用 `demo` 模块运行单个示例，加上 `--show-code` 可以同时打印程序的可读表面语法，加上 `--list` 查看全部 15 个内置用例：

```powershell
# 查看全部内置示例
.\.venv\Scripts\python.exe -m demo --list

# 查看代码并运行 refined 检查器（默认引擎）
.\.venv\Scripts\python.exe -m demo branch --show-code
.\.venv\Scripts\python.exe -m demo array --show-code
.\.venv\Scripts\python.exe -m demo equal-index --show-code
.\.venv\Scripts\python.exe -m demo reborrow-snapshot --show-code
.\.venv\Scripts\python.exe -m demo partial-reborrow --show-code
.\.venv\Scripts\python.exe -m demo take-at --show-code

# 用 Polonius Naive 基线对比同一程序
.\.venv\Scripts\python.exe -m demo array --engine baseline
.\.venv\Scripts\python.exe -m demo branch --engine baseline
```

> 兼容提示：旧入口 `python -m baseline_demo ...` 仍然保留并转发到 `demo`。

### 运行测试与批量对照实验

```powershell
# 全部单元测试与 AST doctest
.\.venv\Scripts\python.exe -m unittest discover -s tests -v
.\.venv\Scripts\python.exe -m doctest frontend/lab_ast.py

# 全套 113 个程序 × 具体执行 Oracle 对照实验
.\.venv\Scripts\python.exe -m experiments.borrow_check
.\.venv\Scripts\python.exe -m experiments.borrow_check --group array
.\.venv\Scripts\python.exe -m experiments.borrow_check --case extern-choose-write-0
```

### 在 Python 中编程调用

```python
from demo import affine
from state_analysis import analyze

result = analyze(affine())
point = result.point_at("body[3]", "write")
assert result.accepted
assert result.slot_at(point, "x").status == "dagger"   # Lent / †int
assert result.slot_at(point, "x").blocked_by == {"L0"} # 父叶上的直接借用者 J
assert result.loans_at(point, "s") == {"L0"}           # 引用叶上的依赖集 W
```

---

## 文档导航

| 文档 | 内容简介 |
|---|---|
| [系统架构与代码导读](docs/architecture.md) | 端到端数据流图、`state_analysis` 内部流水线、模块职责表与源码阅读顺序 |
| [核心设计详解](docs/design.md) | 状态 $\Gamma$、SMT 权限树、借用/失效/回收/清理规则、守卫合流、循环头与已知边界 |
| [语言与契约手册](docs/language-and-contracts.md) | 小语言语义、表面语法与 AST 对照、权限视图节点（`Node`）及函数契约写法 |
| [实验与验证说明](docs/evaluation.md) | 具体执行 Oracle 设计、三组批量实验数据解读、官方 Polonius CLI 差分测试复现 |
| [语言正式文法（BNF）](frontend/language.bnf) | 小语言 v0.6 的完整语法与语义约定 |
