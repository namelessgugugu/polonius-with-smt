# Architecture

本文说明 `polonius-with-smt` 的模块划分、各子系统的实现流程，以及推荐的源码阅读顺序。

---

## Overview

项目由共享前端（`frontend/`）、两套相互独立且零交叉依赖的静态检查器（`state_analysis/`、`baseline/`），以及实验、演示和测试代码（`experiments/`、`demo.py`、`tests/`）组成。三条分析与执行路径均接收同一个 `frontend.lab_ast.Program`：

1. **前向 $\Gamma$ Borrow Checker（`state_analysis/`）**：核心实现，基于 Z3 在 CFG 上做路径敏感与带 refinement 的借用检查，入口为 `state_analysis.analyze`（[\_\_init\_\_.py](../state_analysis/__init__.py)）。
2. **Polonius Naive 基线（`baseline/`）**：参考实现，在整值签名片段上生成 Datalog facts 并做关系不动点求解，入口为 `baseline.analyze`（[\_\_init\_\_.py](../baseline/__init__.py)）。
3. **独立具体解释器（[experiments/concrete.py](../experiments/concrete.py)）**：直接动态执行源 AST，作为检验静态分析的 Soundness Oracle。

![总体架构与数据流](assets/architecture-overview.svg)

---

## Frontend

`frontend/` 负责语言定义、表面语法渲染，以及两套静态检查器共用的 CFG 构造：

1. **AST 构造与结构校验（[lab_ast.py](../frontend/lab_ast.py)）**：程序由 Python 数据类拼装，构造阶段即校验基本结构约束（例如数组长度非负、字段下标仅为 `0`/`1`、生命周期绑定合法、调用实参必须为 `Var`），同时定义前端共用的 `ProgramError`。
2. **表面语法渲染（[pretty.py](../frontend/pretty.py)）**：将任意 `Program` 格式化为 [language.bnf](../frontend/language.bnf) 风格的可读类 Rust 代码，供 `demo.py --show-code` 与文档使用。
3. **共享结构化 CFG 构造（[control_flow.py](../frontend/control_flow.py)）**：`baseline/` 与 `state_analysis/` 的降级器均继承自 `StructuredLowering`，在遍历语句块与控制流时统一完成：
   - 为不同作用域的同名变量分配唯一 `Binding.key`，消除遮蔽别名；
   - 为每个 CFG 程序点标注统一的 `(site, phase)` 源码坐标（例如 `("body[3]", "write")` 表示 AST 中位于 `body[3]` 的语句的 `write` 阶段）；
   - 构建结构化的分支守卫边与循环头节点，

   使两套检查器都能把诊断精确映射回同一条源语句与求值阶段。

---

## State Analysis

`state_analysis/` 是本项目的核心实现，内部按 **“静态校验与指令降级 → 运行态 SMT 转移与不动点求解 → 只读查询”** 分层：

![state_analysis 内部流水线](assets/state-analysis-pipeline.svg)

### 静态校验与指令降级

在进入 Z3 符号求解前，`contracts.py` 与 `refined_ir.py` 先把高级 AST 规整为静态合法的有序指令流，将语法嵌套与求值顺序从 SMT 转移语义中解耦出来：

1. **签名与契约静态校验（[contracts.py](../state_analysis/contracts.py)）**：
   - 递归校验数据类型以及 `main` / `extern` 签名中所有权限视图 `Node`；
   - 检查契约逻辑变量的声明顺序与索引维度（例如 `Arr` 内绑定的数组逻辑变量必须按层索引，不能直接当标量使用，且不能引用未声明的变量）；
   - 对返回 `&'a mut T` 的外部函数，用 `possible_sources` 静态枚举所有生命周期匹配、类型兼容且权限可能满足结果视图的候选子位置，提前拒绝无合法来源的返回签名。
2. **有序原子指令降级（[refined_ir.py](../state_analysis/refined_ir.py)）**：
   - 继承 `StructuredLowering`，在每个 CFG 程序点按确定的求值顺序发出七种原子 `Operation`：`Read`、`Take`、`Lend`、`Write`、`Apply`、`Finish`、`DropSlots`；
   - **调用顺序**：先为每个实参依次创建程序点并发出 `Take` 移入临时槽，再在 `call` 点发出 `Apply`，保证参数从左到右消费；
   - **`reborrow` 与循环不变量**：对 `Reborrow` 视图中引用的外部整数变量（如 `reborrow(*p, At(i, Ready()))` 中的 `i`）先发出 `Read` 冻结求值再发出 `Lend`，并对视图节点及 `While` 上的 `LoopInvariant` 做静态作用域校验；
   - **引用重绑与作用域退出**：给引用绑定重新赋值时（如 `r = &mut *r`），先保持右侧新引用在临时槽中存活并 `DropSlots` 旧句柄，再到 `install` 点执行 `Write`；离开代码块或 `main` 时统一发出 `DropSlots`。

### 运行态分层与查询解耦

降级完成后，核心求解按照 `SmtContext` → `Transfer` → `Engine` 三层协作，并在求解结束后通过 `StateQueries` 与查询层解耦：

1. **`SmtContext`（[smt_context.py](../state_analysis/smt_context.py)）**：持有 `RefinedCFG`，为输入借用（`I_<param>`）与局部借用点（`L0`、`L1` 等）分配整数 ID，管理主求解器 `solver`、轻量候选求解器 `inference_solver` 及证明缓存，并负责诊断归因与记录。
2. **`Transfer(SmtContext)`（[transfer.py](../state_analysis/transfer.py)）**：借助 [logical_tree.py](../state_analysis/logical_tree.py) 的类型导向 SMT 权限树，顺序解释单点上的七种指令，实现借用签发与预言分配（`lend`）、访问失效与最终值结算（`touch`/`invalidate`/`resolve`）、权限与预言回收（`reclaim`/`release`/`recover`）、死 loan 清理（`kill_unborrowed`）以及外部调用与返回检查（`apply`/`opaque_source`/`finish`）。
3. **`Engine(Transfer)`（[solver.py](../state_analysis/solver.py)）**：负责全图前向不动点，维护优先级工作表、在分支汇合处执行共享选择器的守卫合流 `merge`，并在循环头结合 [loop_hints.py](../state_analysis/loop_hints.py) 的绑定依赖切片做有限候选谓词过滤与显式不变量检验。
4. **只读查询解耦（`StateQueries` · [results.py](../state_analysis/results.py)）**：`Engine.run()` 结束时只将程序点到 $\Gamma$ 的映射副本、诊断与剪枝边交给 `StateAnalysis`。后续 `slot_at`（返回 `SlotView`）、`loans_at`、`proves_at` 经由 `StateQueries` 复用 loan 注册表、主求解器与证明缓存，无需继续持有 `Engine`。

---

## Polonius Naive Baseline

`baseline/` 在同一小语言的整值签名子集上实现了完整的 Polonius Naive 参考检查器，用于精度对照及与官方 Rust Polonius CLI 的差分验证：

1. **受限前端降级与事实生成（[lowering.py](../baseline/lowering.py)）**：`NaiveLowering` 继承 `StructuredLowering`，先检查程序不包含 `Node` 契约、非 `int` 元素数组或循环不变量；随后沿 CFG 收集每个程序点的变量使用/定义/移动、借用签发、`subset_base` 以及位置访问与确定覆盖；待全部静态 loan 点收集完毕后（覆盖循环回边），依据 `PlacePath.overlaps` 与 `PlacePath.covers` 生成 `loan_invalidated_at` 和 `loan_killed_at` 事实。
2. **关系不动点求解（[loan_analysis.py](../baseline/loan_analysis.py)）**：`solve(facts)` 先沿 CFG 反向传播变量与 origin 活跃性，再按 Polonius Naive 的规则前向求取 `subset`、`origin_contains_loan_at`、`loan_live_at` 及三类错误关系（`errors`、`move_errors`、`subset_errors`）的最小不动点。
3. **诊断映射**：`diagnostics_for` 将关系表中的冲突元组按程序点 `(site, phase)` 还原为统一的 `Diagnostic`。

---

## Experiments, Demo, and Tests

验证与演示层独立于两套静态检查器，提供动态健全性检验、交互示例与回归测试：

1. **独立具体执行 Oracle（[concrete.py](../experiments/concrete.py) · [concrete_views.py](../experiments/concrete_views.py)）**：绕过 CFG 降级直接解释执行 `Program` AST，为每个整数单元与数组头维护动态借用 tag 栈；在函数调用与返回处核对权限视图、契约逻辑变量、前后件契约与物理子位置来源，将异常精确区分为 `Violation`（程序违规）、`BoundsExit`、`OutsideDomain`、`BadExtern`（外部实现违约）与 `StepLimit`。
2. **批量对照（[cases.py](../experiments/cases.py) · [borrow_check.py](../experiments/borrow_check.py)）**：在 117 个系统生成的程序（核心 `int`/`pair`、数组、外部函数三组）和 389 组输入/实现组合上分别运行前向 $\Gamma$、Polonius Naive（核心/支持片段）与具体解释器，自动检测任何健全性反例或核心片段精度回退。
3. **命令行演示与测试（[demo.py](../demo.py) · `tests/`）**：`demo.py` 提供 17 个可打印表面语法的示例，并通过 `--engine baseline --facts <目录>` 导出供官方 Polonius CLI 使用的输入事实；`tests/` 维护 11 个模块、152 项单元测试（含 57 个程序的官方 Polonius CLI 差分测试）。

---

## Reading Guide

建议按以下顺序阅读源码：

1. **运行示例**：先执行 `python -m demo array --show-code`、`python -m demo prophecy --show-code` 与 `python -m demo reborrow-snapshot --show-code`，再浏览 [demo.py](../demo.py) 了解 AST 构造方式。
2. **数据模型**：阅读 [logical_tree.py](../state_analysis/logical_tree.py) 前 130 行，了解 `Slot(int)`、`Slot(pair)`、`Slot(array)` 的 Z3 Datatype 编码及 `resolve`/`recover` 等基础操作。
3. **静态降级与单点转移**：先浏览 [refined_ir.py](../state_analysis/refined_ir.py) 的七种指令，再阅读 [smt_context.py](../state_analysis/smt_context.py) 与 [transfer.py](../state_analysis/transfer.py) 中的 `touch`、`reclaim`、`release`、`kill_unborrowed`、`lend`、`write`。
4. **全局求解**：阅读 [solver.py](../state_analysis/solver.py) 中的 `merge`、`templates`、`loop_entry` 与 `run`。
5. **基线与 Oracle**：对照 [baseline/loan_analysis.py](../baseline/loan_analysis.py) 与 [experiments/concrete.py](../experiments/concrete.py)，查看静态抽象与动态执行语义的对应关系。
