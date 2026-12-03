# Architecture

本文说明 `polonius-with-smt` 的模块划分、端到端数据流，以及推荐的源码阅读顺序。

---

## Overview

项目由共享前端（`frontend/`）、两套静态检查器（`baseline/`、`state_analysis/`）以及实验、演示和测试代码（`experiments/`、`demo.py`、`tests/`）组成。三个入口均接收同一个 `frontend.lab_ast.Program`：

1. **前向 $\Gamma$ Borrow Checker（`state_analysis/`）**：核心实现，基于 Z3 在 CFG 上做路径敏感与 refinement 的借用检查。
2. **Polonius Naive 基线（`baseline/`）**：参考实现，在整值签名片段上生成 Datalog facts 并做关系不动点求解。
3. **独立具体解释器（`experiments/concrete.py`）**：直接动态执行源 AST，作为检验静态分析的 Soundness Oracle。

![总体架构与数据流](assets/architecture-overview.svg)

### 共享 CFG 与源码坐标对齐

两套静态检查器共用 [control_flow.py](../frontend/control_flow.py) 中的 `StructuredLowering`：

- 为不同作用域的同名变量分配唯一 `Binding.key`，消除遮蔽别名；
- 为每个 CFG 程序点标注统一的 `(site, phase)` 源码坐标（例如 `("body[3]", "write")`）；
- 构建结构化的分支守卫边与循环头节点。

因此两个检查器可将诊断映射回同一条源语句和求值阶段。对 Naive 支持的程序，`StateAnalysis.reachable_facts()` 会用 Naive 前端重新生成 facts，再按 `(site, phase)` 对齐程序点，只保留 $\Gamma$ 到达的点并去掉 $\Gamma$ 剪除的边。

---

## State Analysis Pipeline

前向 $\Gamma$ 检查器内部按“静态校验与降级 → SMT 上下文 → 单点转移 → 全局不动点 → 只读查询”分层：

![state_analysis 内部流水线](assets/state-analysis-pipeline.svg)

### 运行态分层：`SmtContext` → `Transfer` → `Engine`

1. **`SmtContext`（[smt_context.py](../state_analysis/smt_context.py)）**：持有 `RefinedCFG`，为输入借用（`I_<param>`）与局部借用点（`L0`、`L1` 等）分配整数 ID，管理主求解器 `solver`、候选求解器 `inference_solver` 及证明缓存，并记录诊断。
2. **`Transfer(SmtContext)`（[transfer.py](../state_analysis/transfer.py)）**：实现单个程序点的操作语义，解释 `Read`、`Take`、`Lend`、`Write`、`Apply`、`Finish`、`DropSlots` 七种有序指令，处理借用签发、失效（`touch`/`invalidate`）、回收（`reclaim`/`release`）和死 loan 清理（`kill_unborrowed`）。
3. **`Engine(Transfer)`（[solver.py](../state_analysis/solver.py)）**：负责全图数据流不动点，维护优先级工作表、执行共享选择器的分支合流 `merge`，并在循环头用有限候选谓词集合进行归纳拓宽。
4. **只读查询解耦（`StateQueries`）**：`Engine.run()` 结束时只把程序点到 $\Gamma$ 的映射副本、诊断和剪枝边交给 `StateAnalysis`。后续投影和谓词查询经由只读对象 `StateQueries` 复用 loan 注册表、主求解器与证明缓存，无需继续持有 `Engine`。

---

## Modules

### `frontend/` · 语言定义、渲染与共享前端

| 文件 | 职责 |
|---|---|
| [language.bnf](../frontend/language.bnf) | 小语言 v0.6 的正式文法与语义约定 |
| [lab_ast.py](../frontend/lab_ast.py) | AST 数据类（含递归数组类型 `Array(element, length)`）、结构校验及 `ProgramError` |
| [pretty.py](../frontend/pretty.py) | AST Pretty-Printer，将 `Program` 渲染为 `language.bnf` 表面语法 |
| [control_flow.py](../frontend/control_flow.py) | `ControlFlowGraph`、`PlacePath` 重叠/覆盖判定、`Diagnostic`、`StructuredLowering` |

### `baseline/` · Polonius Naive 基线

| 文件 | 职责 |
|---|---|
| [\_\_init\_\_.py](../baseline/__init__.py) | 公开入口 `baseline.analyze(program)` |
| [lowering.py](../baseline/lowering.py) | `NaiveLowering`：在整值签名片段上生成 Polonius 输入 facts，并将求解结果映射回源码诊断 |
| [loan_analysis.py](../baseline/loan_analysis.py) | `Facts`、`Output` 及与官方 Polonius Naive 规则（R1–R9、liveness、move）对齐的集合不动点求解器 |

### `state_analysis/` · 前向 $\Gamma$ 检查器

| 文件 | 职责 |
|---|---|
| [\_\_init\_\_.py](../state_analysis/__init__.py) | 公开入口 `state_analysis.analyze(program, timeout_ms=1500)` |
| [contracts.py](../state_analysis/contracts.py) | 校验数据类型、签名权限需求与快照作用域，枚举外部函数可能返回的子位置 |
| [refined_ir.py](../state_analysis/refined_ir.py) | 将源语句展开为按求值顺序排列的原子指令（例如先从左到右 `Take` 实参，再 `Apply` 调用） |
| [logical_tree.py](../state_analysis/logical_tree.py) | 类型导向的 Z3 Datatype 构造（`empty`/`ready`/`lent`/`pair`/`arr`）及 `weaken`、`update_selected` |
| [smt_context.py](../state_analysis/smt_context.py) | `Gamma`、`Root`、`LoanInfo`、`SmtContext` 与只读查询层 `StateQueries` |
| [transfer.py](../state_analysis/transfer.py) | `Location` 与 `Transfer`（单点转移语义、借用生命周期、外部函数与返回检查） |
| [loop_hints.py](../state_analysis/loop_hints.py) | 绑定级前后向依赖切片，为循环头收集相关整数阈值与可见守卫表达式 |
| [solver.py](../state_analysis/solver.py) | `Engine`：前向工作表、守卫合流、循环头有限谓词抽象与显式不变量检验 |
| [results.py](../state_analysis/results.py) | `StateAnalysis` 与 `SlotView` 只读查询接口，支持在 Naive 片段上导出剪枝后的 facts |

### 演示、实验与测试

| 文件 / 目录 | 职责 |
|---|---|
| [demo.py](../demo.py) | 命令行入口，内置 15 个对比示例，支持 `--show-code`、`--list`、`--engine`、`--facts` |
| [experiments/concrete.py](../experiments/concrete.py) · [concrete_views.py](../experiments/concrete_views.py) | 独立具体执行解释器与动态引用栈 / 契约核对 |
| [experiments/cases.py](../experiments/cases.py) · [borrow_check.py](../experiments/borrow_check.py) | 113 个系统生成的实验用例与批量对照脚本 |
| `tests/` | 10 个单元测试模块（136 项测试），覆盖前端、Pretty-Printer、Naive 差分、逻辑槽、契约、循环提示与具体实验 |

---

## Reading Guide

建议按以下顺序阅读源码：

1. **运行示例**：先执行 `python -m demo array --show-code` 与 `python -m demo reborrow-snapshot --show-code`，再浏览 [demo.py](../demo.py) 了解 AST 构造方式。
2. **数据模型**：阅读 [logical_tree.py](../state_analysis/logical_tree.py) 前 120 行，了解 `Slot(int)`、`Slot(pair)`、`Slot(array)` 的 Z3 Datatype 编码。
3. **单点转移**：阅读 [smt_context.py](../state_analysis/smt_context.py) 与 [transfer.py](../state_analysis/transfer.py) 中的 `touch`、`reclaim`、`release`、`kill_unborrowed`、`lend`、`write`。
4. **全局求解**：阅读 [solver.py](../state_analysis/solver.py) 中的 `merge`、`templates`、`loop_entry` 与 `run`。
5. **基线与 Oracle**：对照 [baseline/loan_analysis.py](../baseline/loan_analysis.py) 与 [experiments/concrete.py](../experiments/concrete.py)，查看静态抽象与动态执行语义的对应关系。
