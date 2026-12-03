# 实验、独立验证与复现指南

为了避免“静态分析器自己检验自己”的循环论证，`polonius-with-smt` 建立了三层独立验证体系：

1. **单元测试（`tests/`）**：共 10 个模块、136 个测试方法，覆盖 AST、Pretty-Printer、逻辑权限树、循环提示、契约边界与状态转移；另有 5 个可单独运行的 [AST doctest 示例](../frontend/lab_ast.py)；
2. **独立具体解释器 Oracle（`experiments/`）**：在 113 个程序、381 组具体输入与外部实现上直接动态执行源 AST，检验 $\Gamma$ 的健全性与精度；
3. **官方 Rust Polonius CLI 差分测试（[test_baseline.py](../tests/test_baseline.py)）**：将本项目 Python 版 Naive 求解器与官方 Rust Polonius 源码编译出的二进制逐元组比对，确保基线实现零偏差。

---

## 1. 独立具体解释器（Soundness Oracle）

[experiments/concrete.py](../experiments/concrete.py) 与 [experiments/concrete_views.py](../experiments/concrete_views.py) 直接解释执行 `frontend.lab_ast.Program`，**完全不复用 `state_analysis/` 或 `baseline/` 的任何代码**：

- **动态借用栈模型**：每个具体整数单元与数组头（`Cell`）维护一个动态借用 tag 栈；每次运行时借用分配全局唯一的新 tag，再借用时固定被选中的物理存储单元；经所有者或祖先访问时，弹出并撤销该单元上更深层的所有后代 tag。
- **契约与外部实现核对**：
  - 调用外部函数时，解释器严格按语义先从左到右移动全部实参，再按形参顺序核对权限视图并捕获入口快照（含同一视图内的跨下标快照，见 [语言与契约手册](language-and-contracts.md)），最后基于这些快照检查 `requires`；
  - 执行绑定的具体函数体后，核对返回值权限、后件 `ensures`（在有限数组上逐下标展开验证 `ForAllIndex`）以及返回引用是否指向物理同一子位置；
  - 同一外部函数签名可以挂接**多份不同实现**（例如分别返回 `a[0]` 与 `a[1]`，或在返回前修改决定视图的下标）。
- **负对照与边界回归**：[test_array_contract_experiment.py](../tests/test_array_contract_experiment.py) 既覆盖了外部调用实参与 `main` 返回值上的跨下标快照（及读取未定义快照的诊断），也刻意构造违约的外部函数体（破坏后件、改写未获准下标、返回错误生命周期），确认解释器能够准确将其归类为 `BadExtern`（外部实现违约）而非误判调用方。

---

## 2. 批量对照实验结果

运行 `python -m experiments.borrow_check` 会对 [experiments/cases.py](../experiments/cases.py) 中的全部 113 个程序、381 组（输入 × 外部实现）组合进行评测（默认步数预算为每次执行最多 128 条语句或循环条件）：

| 实验组 | $\Gamma$ 判定 | 程序数 | 正常完成 | 借用/移动/契约违规 | 下标越界终止 | 输入不满足前件或视图 |
|---|---|---:|---:|---:|---:|---:|
| 核心 `int` / `pair` | 接受 | 35 | 68 | **0** | 0 | 0 |
| 核心 `int` / `pair` | 拒绝 | 35 | 27 | 42 | 0 | 0 |
| 数组 `array` | 接受 | 11 | 31 | **0** | 30 | 0 |
| 数组 `array` | 拒绝 | 13 | 43 | 17 | 32 | 0 |
| 外部函数 `extern` | 接受 | 8 | 34 | **0** | 6 | 3 |
| 外部函数 `extern` | 拒绝 | 11 | 30 | 17 | 0 | 1 |

### 关键观察

1. **零健全性反例**：在全部 381 组执行中，没有任何一个被 $\Gamma$ 接受的程序在具体执行中触发借用、移动或契约违规（违规列全为 `0`），全部组合均在步数预算内结束，且配套外部实现全部履约。
2. **核心片段相对精度严格优于 Naive**：在核心 `int` / `pair` 组的 70 个程序中，Polonius Naive 接受的 34 个程序**全部被 $\Gamma$ 接受**，同时 $\Gamma$ 额外接受了 `snapshot-y`（条件重绑定父引用后，子引用仍保持指向 `x` 的快照，写 `y` 不冲突）。
3. **数组头权限差异（`array-header-full`）**：在数组扩展组中出现一个 Naive 接受而 $\Gamma$ 拒绝的对照案例——程序借出整个数组后先读 `len(a)` 再读 `len(*r)`。`baseline` 将数组长度编码为编译期常量，因此放行；而 $\Gamma$ 与具体解释器都将 `header` 建模为独立借用权限，读 `len(a)` 撤销了 `*r` 的数组头权限，故在第二次 `len(*r)` 时均正确报错。
4. **多实现外部函数的非确定性检验（`extern-choose-write-0`）**：外部函数签名允许返回指向 `a[0]` 或 `a[1]` 的输入引用；调用方写 `a[0]` 后再解引用返回值。具体执行中，同一输入在“返回 `a[0]`”的实现上触发借用错误，在“返回 `a[1]`”的实现上正常完成，而 $\Gamma$ 正确拒绝了该不安全的调用方；把写入改到 `a[2]` 后，两份实现均正常完成，$\Gamma$ 也予以接受。

只要出现以下任一异常，`experiments.borrow_check` 会以**非零退出码**失败：
- $\Gamma$ 接受但具体执行发生违规（soundness 反例）；
- 核心片段中 Naive 接受但 $\Gamma$ 拒绝（精度反例）；
- 外部实现违反自身声明契约（`BadExtern`）；
- 任何具体执行耗尽步数预算（`StepLimit`）。

---

## 3. 官方 Rust Polonius CLI 差分测试

差分测试（[test_baseline.py](../tests/test_baseline.py)）遍历 `cases()` 的 57 个程序：对每个程序，用本项目的 Naive 前端生成同一份输入 facts，分别送入 Python 求解器 `baseline.loan_analysis.solve` 与官方 Rust Polonius CLI（提交 [`bfd4c945`](https://github.com/rust-lang/polonius/tree/bfd4c945b7713d0e66a3cde80475d9a4494740df)）的 `Naive` 模式，逐元组比对六张关系表：

- **三张错误表**：`errors`、`move_errors`、`subset_errors`；
- **三张分析表**：`loan_live_at`、`origin_live_on_entry`、`origin_contains_loan_at`。

测试优先读取环境变量 `POLONIUS_BIN`；未设置时在 Windows 上默认查找 `..\.work\polonius-baseline-ref\upstream\target\debug\polonius.exe`。若二进制不存在，`unittest` 会将该项标为 `skipped`。

首次编译官方 CLI 时，可在 `polonius-with-smt/` 目录下执行：

```powershell
$upstream = '..\.work\polonius-baseline-ref\upstream'
git clone --no-checkout https://github.com/rust-lang/polonius.git $upstream
git -C $upstream checkout --detach bfd4c945b7713d0e66a3cde80475d9a4494740df
cargo build --locked --manifest-path "$upstream\Cargo.toml" --bin polonius
```

> **提示**：若工作区已有依赖缓存，可在 `cargo build` 前设置 `$env:CARGO_HOME = (Resolve-Path '..\.work\polonius-baseline-ref\cargo').Path` 复用缓存。

---

## 4. 完整复现命令

在 `polonius-with-smt/` 目录下的 PowerShell 中运行：

```powershell
# 1. 运行全部单元测试与 AST doctest
.\.venv\Scripts\python.exe -m unittest discover -s tests -v
.\.venv\Scripts\python.exe -m doctest frontend/lab_ast.py

# 2. 运行批量具体执行对照实验（全量 / 分组 / 单例详情）
.\.venv\Scripts\python.exe -m experiments.borrow_check
.\.venv\Scripts\python.exe -m experiments.borrow_check --group core
.\.venv\Scripts\python.exe -m experiments.borrow_check --group array
.\.venv\Scripts\python.exe -m experiments.borrow_check --group extern
.\.venv\Scripts\python.exe -m experiments.borrow_check --case extern-choose-write-0

# 3. 单独运行 57 个程序的官方差分测试
.\.venv\Scripts\python.exe -m unittest -v tests.test_baseline.BaselineTests.test_upstream_naive_on_identical_facts

# 4. 导出单个示例的 facts 并查看官方 CLI 输出
$polonius = if ($env:POLONIUS_BIN) {
    $env:POLONIUS_BIN
} else {
    '..\.work\polonius-baseline-ref\upstream\target\debug\polonius.exe'
}
.\.venv\Scripts\python.exe -m demo branch --engine baseline --facts ..\.work\branch-facts
& $polonius -a Naive --show-tuples -v -o ..\.work\branch-output ..\.work\branch-facts
```
