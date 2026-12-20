# Validation and Evaluation

`polonius-with-smt` 通过三层独立机制验证静态检查器的正确性与基线一致性：

1. **单元测试（`tests/`）**：共 11 个模块、152 个测试方法，覆盖前端 AST、Pretty-Printer、逻辑权限树、预言变量、循环提示、契约与状态转移。另有 5 个 [AST doctest 示例](../frontend/lab_ast.py)。
2. **独立具体解释器 Oracle（`experiments/`）**：在 117 个程序、389 组输入与外部函数实现组合上直接动态执行源 AST，检验 $\Gamma$ 的健全性与精度。
3. **官方 Rust Polonius CLI 差分测试（[test_baseline.py](../tests/test_baseline.py)）**：在 57 个基线程序上将 Python 版 Naive 求解器与官方 CLI 的六张输出关系表逐元组比对。

---

## Soundness Oracle

[experiments/concrete.py](../experiments/concrete.py) 与 [experiments/concrete_views.py](../experiments/concrete_views.py) 直接解释执行 `frontend.lab_ast.Program`，不复用 `state_analysis/` 或 `baseline/` 的代码：

- **动态借用栈模型**：每个整数单元与数组头（`Cell`）维护动态借用 tag 栈。每次借用分配唯一新 tag，再借用时固定选中的物理单元；经所有者或祖先访问时，弹出并撤销该单元上更深层的后代 tag。
- **契约与外部实现核对**：
  - 调用外部函数时，先从左到右移动全部实参，再按形参顺序核对权限视图、绑定入口契约逻辑变量，最后检查 `requires`；
  - 执行具体函数体后，核对返回值权限、`ensures`（在有限数组上逐下标展开检验 `ForAllIndex`）以及返回引用是否指向同一物理子位置；
  - 同一外部函数签名可挂接多份实现（例如分别返回 `a[0]` 与 `a[1]`，或在返回前修改决定视图的下标）。
- **负对照与边界回归**：[test_array_contract_experiment.py](../tests/test_array_contract_experiment.py) 覆盖同一视图内的跨下标逻辑变量与未定义逻辑变量诊断（见 [Language and Contracts](language-and-contracts.md)），并构造刻意违约的外部函数体（破坏后件、改写未获准下标、返回错误生命周期），验证解释器将其归类为 `BadExtern` 而非调用方错误。

---

## Benchmark Results

运行 `python -m experiments.borrow_check` 对 [experiments/cases.py](../experiments/cases.py) 中的全部 117 个程序、389 组（输入 × 外部实现）组合进行评测（默认步数预算为每次执行 128 条语句或循环条件）。

### $\Gamma$ 与具体执行 Oracle 对照

| 实验组 | $\Gamma$ 判定 | 程序数 | 正常完成 | `Violation` | 下标越界终止 | 输入不满足前件或视图 |
|---|---|---:|---:|---:|---:|---:|
| 核心 `int` / `pair` | 接受 | 36 | 70 | **0** | 0 | 0 |
| 核心 `int` / `pair` | 拒绝 | 36 | 28 | 43 | 0 | 0 |
| 数组 `array` | 接受 | 12 | 33 | **0** | 30 | 0 |
| 数组 `array` | 拒绝 | 14 | 43 | 19 | 32 | 0 |
| 外部函数 `extern` | 接受 | 8 | 34 | **0** | 6 | 3 |
| 外部函数 `extern` | 拒绝 | 11 | 30 | 17 | 0 | 1 |

`Violation` 表示具体解释器在被测程序中发现借用、移动、权限、类型、返回生命周期或函数契约错误。

### $\Gamma$ 与 Polonius Naive 静态判定对照

在全部 117 个程序中，97 个落在 Polonius Naive 支持的语言子集内，其余 20 个（外部函数契约与嵌套数组）超出 Naive 的表达范围：

| $\Gamma$ 判定 | Naive 接受 | Naive 拒绝 | 超出 Naive 语言 | 合计 |
|---|---:|---:|---:|---:|
| $\Gamma$ 接受 | 35 | **11** | 10 | 56 |
| $\Gamma$ 拒绝 | 1（`array-header-full`） | 50 | 10 | 61 |

### 预言变量的正反例

下表使用同一组新程序，对比改动前的检查器（`2acd10a`）与加入预言变量后的结果。每个程序均有两组输入，Naive 均拒绝。可用 `python -m experiments.borrow_check --case <程序名>` 查看当前检查结果。

| 程序 | 改动前 $\Gamma$ | 当前 $\Gamma$ | 具体执行 |
|---|---|---|---|
| `prophecy-guard-unreachable` | 拒绝 | 接受 | 2 次正常完成 |
| `prophecy-guard-reachable` | 拒绝 | 拒绝 | 1 次正常完成，1 次违规 |
| `array-prophecy-distinct` | 拒绝 | 接受 | 2 次正常完成 |
| `array-prophecy-overlap` | 拒绝 | 拒绝 | 2 次违规 |

第一组在两个分支中通过引用分别写入 1 或 2。随后读取所有者会撤销旧引用，只有检查值为 1 的分支可能再次使用它，检查值为 0 的分支不可达。第二组通过引用将下标写成 1 或 0，然后同时使用 `arr[0]` 和 `arr[pos]` 的可变借用。恢复下标的最终值后，检查器可以区分这两笔借用是否冲突。另见 [预言变量回归测试](../tests/test_prophecy.py)。

### 关键观察

1. **未观察到健全性反例**。389 组执行中，$\Gamma$ 接受的程序对应 176 组，其中 137 组正常完成，36 组因下标越界终止，3 组输入不满足入口条件，均未触发 `Violation`。所有组合均在步数预算内结束，配套外部实现均履约。
2. **与 Naive 的差异**。在 Naive 支持的 97 个程序中，有 11 个被 Naive 拒绝而被 $\Gamma$ 接受（核心组为 `snapshot-y` 和 `prophecy-guard-unreachable`，数组和 extern 组共 9 个）。在核心 `int` / `pair` 组的 72 个程序中，Naive 接受的 34 个程序全部被 $\Gamma$ 接受。
3. **数组头权限差异（`array-header-full`）**：唯一“Naive 接受但 $\Gamma$ 拒绝”的扩展组案例——程序借出整个数组后先读 `len(a)` 再读 `len(*r)`。`baseline` 将数组长度编码为常量因而放行；$\Gamma$ 与具体解释器都将 `header` 建模为独立权限，读 `len(a)` 撤销了 `*r` 的数组头权限，两者在第二次 `len(*r)` 时均报错。
4. **多实现外部函数的非确定性（`extern-choose-write-0`）**：外部函数签名允许返回 `a[0]` 或 `a[1]` 的输入引用；调用方写 `a[0]` 后再使用返回值。同一输入在返回 `a[0]` 的实现上触发借用错误，在返回 `a[1]` 的实现上正常完成，$\Gamma$ 拒绝该调用方；改为写 `a[2]` 后两份实现均正常完成，$\Gamma$ 亦接受。

出现以下任一情况时，`experiments.borrow_check` 以非零状态码退出：
- $\Gamma$ 接受但具体执行触发 `Violation`（健全性反例）；
- 核心片段中 Naive 接受但 $\Gamma$ 拒绝（精度反例）；
- 外部实现违反自身契约（`BadExtern`）；
- 具体执行耗尽步数预算（`StepLimit`）。

> **说明**：具体执行 Oracle 是在上述有限输入、配套外部实现与 128 步预算内的经验性健全性检验，不替代形式化健全性证明；已知语义边界（如零权限引用返回）见 [Design](design.md)。

---

## Upstream Polonius Differential Testing

差分测试（[test_baseline.py](../tests/test_baseline.py)）遍历 `cases()` 的 57 个程序：对每个程序，Naive 前端生成同一份输入 facts，分别交给 Python 求解器 `baseline.loan_analysis.solve` 与官方 Rust Polonius CLI（提交 [`bfd4c945`](https://github.com/rust-lang/polonius/tree/bfd4c945b7713d0e66a3cde80475d9a4494740df)）的 `Naive` 模式，逐元组比对六张关系表：

- **三张错误表**：`errors`、`move_errors`、`subset_errors`；
- **三张分析表**：`loan_live_at`、`origin_live_on_entry`、`origin_contains_loan_at`。

测试优先读取环境变量 `POLONIUS_BIN`；未设置时在 Windows 上默认查找 `..\.work\polonius-baseline-ref\upstream\target\debug\polonius.exe`。若二进制不存在，`unittest` 会将该项标为 `skipped`。

首次编译官方 CLI 时，在 `polonius-with-smt/` 目录下执行：

```powershell
$upstream = '..\.work\polonius-baseline-ref\upstream'
git clone --no-checkout https://github.com/rust-lang/polonius.git $upstream
git -C $upstream checkout --detach bfd4c945b7713d0e66a3cde80475d9a4494740df
cargo build --locked --manifest-path "$upstream\Cargo.toml" --bin polonius
```

> 若工作区已有依赖缓存，可在 `cargo build` 前设置 `$env:CARGO_HOME = (Resolve-Path '..\.work\polonius-baseline-ref\cargo').Path` 复用缓存。

---

## Reproduction

在 `polonius-with-smt/` 目录下的 PowerShell 中执行：

```powershell
# 1. 全部单元测试与 AST doctest
.\.venv\Scripts\python.exe -m unittest discover -s tests -v
.\.venv\Scripts\python.exe -m doctest frontend/lab_ast.py

# 2. 批量具体执行对照实验（全量 / 分组 / 单例）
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
