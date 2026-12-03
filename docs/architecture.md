# 系统架构与代码导读

本文说明 `polonius-lab` 的模块划分、端到端数据流，以及推荐的源码阅读顺序。

## 总体架构与数据流

项目由语言前端（`frontend/`）、两套静态检查器（`baseline/`、`state_analysis/`）以及实验、演示和测试代码（`experiments/`、`demo.py`、`tests/`）组成。三个入口都接收同一个 `frontend.lab_ast.Program`。两套静态检查器共用结构化 CFG 构造，具体解释器直接执行 AST。

1. **前向 $\Gamma$ 检查器（`state_analysis/`）**：核心实现，基于 Z3 做路径敏感与值精化的借用检查。
2. **Polonius Naive 基线（`baseline/`）**：参考实现，在整值签名片段上导出 Datalog facts 并做关系不动点求解。
3. **独立具体解释器（`experiments/concrete.py`）**：动态执行源 AST，作为检验静态分析健全性的 Oracle。

```mermaid
flowchart LR
    ast["Program AST<br/>frontend/lab_ast.py"]
    pretty["表面语法渲染<br/>frontend/pretty.py"]
    cfg["共享结构化 CFG 构造<br/>frontend/control_flow.py"]

    ast --> pretty
    ast --> cfg
    ast --> concrete

    subgraph baselinePkg ["baseline/ · Polonius Naive 基线"]
        blLower["NaiveLowering<br/>baseline/lowering.py"]
        blSolve["关系不动点求解<br/>baseline/loan_analysis.py"]
        blOut["Analysis & Diagnostics"]
        blLower --> blSolve --> blOut
    end

    subgraph gammaPkg ["state_analysis/ · 前向 Γ 检查器"]
        irLower["RefinedCFG + 有序指令<br/>refined_ir.py · contracts.py"]
        engine["Engine 不动点求解器<br/>solver.py · loop_hints.py"]
        transfer["单点转移与 SMT 上下文<br/>transfer.py · smt_context.py · logical_tree.py"]
        res["StateAnalysis & SlotView<br/>results.py"]
        irLower --> engine
        engine <--> transfer
        engine --> res
    end

    subgraph oraclePkg ["experiments/ · 独立验证"]
        concrete["具体解释器<br/>concrete.py · concrete_views.py"]
        compare["批量对照<br/>borrow_check.py · cases.py"]
        concrete --> compare
    end

    cfg --> blLower
    cfg --> irLower
    blOut --> compare
    res --> compare
```

### 为什么两套静态检查器共享 CFG？

[control_flow.py](../frontend/control_flow.py) 中的 `StructuredLowering` 统一完成了：
- 为嵌套作用域中的同名变量分配唯一 `Binding.key`（消除遮蔽导致的别名）；
- 为每个 CFG 程序点标注统一的 `(site, phase)` 源码坐标（例如 `("body[3]", "write")`）；
- 构建结构化的分支守卫边与循环头节点。

两个检查器都用源码坐标把诊断映射回同一条语句和求值阶段。对 Naive 也支持的程序，`StateAnalysis.reachable_facts()` 用 Naive 前端重新生成 facts，再按 `(site, phase)` 对齐程序点，只保留有 $\Gamma$ 状态的点，并去掉 $\Gamma$ 已剪除的边。

---

## `state_analysis/` 内部流水线

前向 $\Gamma$ 检查器内部按照 **“前端校验与降级 → SMT 编码与求解上下文 → 单点转移语义 → 全局不动点求解 → 只读查询”** 分为清晰的分层：

```mermaid
flowchart TB
    prog["Program AST"] --> contracts["contracts.py<br/>静态校验签名、Node 视图与快照作用域"]
    contracts --> ir["refined_ir.py<br/>生成 RefinedCFG 与按求值顺序排列的 Operation"]
    ir --> ctx["smt_context.py · SmtContext<br/>loan 注册表 · 主求解器与候选求解器 · 诊断"]
    ctx -->|创建| queries["smt_context.py · StateQueries<br/>槽与 loan 查询 · 纯表达式观察 · 主求解器证明"]
    tree["logical_tree.py<br/>类型导向 SMT Datatype · weaken · update_selected"] -.提供树操作.-> ctx
    tree -.提供树操作.-> transfer
    ctx --> transfer["transfer.py · Transfer<br/>entry · location · touch/reclaim/release/kill_unborrowed<br/>lend · write · apply/opaque_source · finish"]
    hints["loop_hints.py<br/>绑定依赖切片"] -.提供整数阈值与守卫.-> solver
    transfer --> solver["solver.py · Engine<br/>工作表 · 守卫合流 · 循环头候选生成与过滤"]
    solver -->|程序点状态、诊断与剪枝边| results["results.py · StateAnalysis / SlotView<br/>slot_at · loans_at · proves_at · reachable_facts"]
    queries -->|查询支持| results
```

### 三层类层次与结果解耦：`SmtContext` → `Transfer` → `Engine`

为了同时保证模块职责单一和查询/测试接口简洁，`state_analysis` 的核心运行态分为三层，并与只读查询层解耦：

1. **`SmtContext`（[smt_context.py](../state_analysis/smt_context.py)）**：负责底层求解上下文——持有降级后的 `RefinedCFG`，为输入借用（`I_<param>`）与局部借用点（`L0`、`L1` 等）分配整数 ID，管理主求解器 `solver`、候选求解器 `inference_solver` 及证明缓存，并记录当前程序点的诊断。
2. **`Transfer(SmtContext)`（[transfer.py](../state_analysis/transfer.py)）**：专注**单个程序点的操作语义**——解释 `Read`、`Take`、`Lend`、`Write`、`Apply`、`Finish`、`DropSlots` 七种有序指令，管理借用签发、失效（`touch`/`invalidate`）、回收（`reclaim`/`release`）和死 loan 清理（`kill_unborrowed`）。
3. **`Engine(Transfer)`（[solver.py](../state_analysis/solver.py)）**：专注**全图数据流不动点**——维护工作表、执行共享选择器的分支合流 `merge`，并在循环头通过有限候选谓词集合进行归纳拓宽（widening）。
4. **只读查询解耦（`StateQueries`）**：`Engine.run()` 结束时只把程序点到 $\Gamma$ 的映射副本、诊断和剪枝边交给 `StateAnalysis`。后续所有的槽投影与谓词查询都通过轻量级只读对象 `StateQueries` 复用 loan 注册表、主求解器与证明缓存，无需继续持有整个 `Engine`（工作表与循环候选可在求解结束后释放）。

---

## 目录与模块职责总览

### `frontend/` —— 语言定义、渲染与共享前端

| 文件 | 职责 |
|---|---|
| [language.bnf](../frontend/language.bnf) | 小语言 v0.6 的形式化文法与语义约定说明 |
| [lab_ast.py](../frontend/lab_ast.py) | AST 数据类（含递归数组类型 `Array(element, length)`）、结构校验及前端共用的 `ProgramError` |
| [pretty.py](../frontend/pretty.py) | AST Pretty-Printer，将 `Program` 渲染为 `language.bnf` 表面语法 |
| [control_flow.py](../frontend/control_flow.py) | `ControlFlowGraph`、`PlacePath` 重叠/覆盖判定、`Diagnostic`、`StructuredLowering` 抽象基类 |

### `baseline/` —— Polonius Naive 参考实现

| 文件 | 职责 |
|---|---|
| [\_\_init\_\_.py](../baseline/__init__.py) | 公开入口 `baseline.analyze(program)` |
| [lowering.py](../baseline/lowering.py) | `NaiveLowering`：在整值签名片段上生成 Polonius 输入 facts，并将求解结果映射回源码诊断 |
| [loan_analysis.py](../baseline/loan_analysis.py) | `Facts`、`Output` 以及与官方 Polonius Naive 规则（R1–R9、liveness、move）对齐的集合不动点求解器 |

### `state_analysis/` —— 前向符号状态 $\Gamma$ 检查器

| 文件 | 职责 |
|---|---|
| [\_\_init\_\_.py](../state_analysis/__init__.py) | 公开入口 `state_analysis.analyze(program, timeout_ms=1500)` |
| [contracts.py](../state_analysis/contracts.py) | 递归校验数据类型、签名中的权限需求和快照作用域，枚举外部函数可能返回的子位置 |
| [refined_ir.py](../state_analysis/refined_ir.py) | 将源语句展开为按求值顺序排列的原子指令（例如先从左到右 `Take` 全部实参，再 `Apply` 调用） |
| [logical_tree.py](../state_analysis/logical_tree.py) | 类型导向的 Z3 Datatype 构造（`empty`/`ready`/`lent`/`pair`/`arr`）及权限削弱 `weaken`、选择更新 `update_selected` |
| [smt_context.py](../state_analysis/smt_context.py) | 定义 `Gamma`、`Root` 和 `LoanInfo`。`SmtContext` 管理求解与诊断，`StateQueries` 提供分析过程和结果共用的观察与证明操作 |
| [transfer.py](../state_analysis/transfer.py) | `Location` 与 `Transfer`（单点转移语义、借用生命周期、外部函数与返回检查） |
| [loop_hints.py](../state_analysis/loop_hints.py) | 绑定级前后向依赖切片，为循环头收集相关整数阈值与可见守卫表达式 |
| [solver.py](../state_analysis/solver.py) | `Engine`：前向工作表、守卫合流、循环头有限谓词抽象与显式不变量检验 |
| [results.py](../state_analysis/results.py) | `StateAnalysis` 与 `SlotView` 提供程序点、权限子树与谓词查询，支持在 Naive 语言片段上导出剪枝后的 facts |

### 演示、实验与测试

| 文件 / 目录 | 职责 |
|---|---|
| [demo.py](../demo.py) | 统一命令行入口，内置 15 个对比示例，支持 `--show-code`、`--list`、`--engine`、`--facts` |
| [baseline_demo.py](../baseline_demo.py) | 向后兼容的旧入口（转发至 `demo.py`） |
| [experiments/concrete.py](../experiments/concrete.py) · [concrete_views.py](../experiments/concrete_views.py) | 独立具体执行解释器与动态引用栈 / 契约核对 |
| [experiments/cases.py](../experiments/cases.py) · [borrow_check.py](../experiments/borrow_check.py) | 113 个系统生成的实验用例与批量对照脚本 |
| `tests/` | 10 个单元测试模块，覆盖语言前端、Pretty-Printer、Naive 差分、逻辑槽、契约、循环提示与具体实验 |

---

## 推荐源码阅读顺序

如果你是第一次阅读本仓库的代码，建议按以下顺序逐步深入：

1. **看例子建立直觉**：先运行 `python -m demo array --show-code` 与 `python -m demo reborrow-snapshot --show-code`，再浏览 [demo.py](../demo.py) 了解程序是如何构造的。
2. **理解数据模型**：阅读 [logical_tree.py](../state_analysis/logical_tree.py) 前 120 行，看清楚 `Slot(int)`、`Slot(pair)`、`Slot(array)` 如何映射为 Z3 Datatype。
3. **跟踪单点转移**：阅读 [smt_context.py](../state_analysis/smt_context.py) 和 [transfer.py](../state_analysis/transfer.py) 中的 `touch`、`reclaim`、`release`、`kill_unborrowed`、`lend`、`write`，理解一次借用与撤销如何改写 `Gamma`。
4. **看全局求解**：阅读 [solver.py](../state_analysis/solver.py) 中的 `merge`、`templates`、`loop_entry` 与 `run`，理解分支合流和循环不动点如何收敛。
5. **对照基线与 Oracle**：对比阅读 [baseline/loan_analysis.py](../baseline/loan_analysis.py) 与 [experiments/concrete.py](../experiments/concrete.py)，体会静态抽象与动态执行语义之间的对应关系。
