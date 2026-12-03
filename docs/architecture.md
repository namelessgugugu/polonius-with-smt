# 项目架构图

`frontend/`、`baseline/`、`state_analysis/` 是项目根目录下并列的三个 Python 包。图中连线表示代码归属，包内文件名相对于该包目录。两套静态检查器共用 `frontend/` 的 AST 和 CFG 构造代码。具体解释器归在验证部分，它直接执行源 AST，为静态判定提供对照。

```mermaid
flowchart TB
    lab["Polonius 借用检查实验"]
    lab --- front["frontend/ · 语言与共享前端<br/>语言语法 · language.bnf<br/>AST 与签名 · lab_ast.py<br/>CFG 构造 · control_flow.py"]
    lab --- naive["baseline/ · Polonius Naive 基线<br/>入口 · baseline.analyze<br/>facts 生成 · lowering.py<br/>关系求解 · loan_analysis.py"]
    lab --- gamma["state_analysis/ · 前向 Γ 检查器<br/>入口 · state_analysis.analyze"]
    lab --- validation["运行与验证"]

    gamma --- ir["有序指令与契约<br/>refined_ir.py<br/>contracts.py"]
    gamma --- transfer["逻辑权限树与单点转移<br/>logical_tree.py<br/>transfer.py"]
    gamma --- solver["循环候选与不动点求解<br/>loop_hints.py<br/>solver.py"]
    gamma --- queries["结果查询<br/>results.py"]

    validation --- concrete["独立具体解释器<br/>experiments/concrete.py<br/>experiments/concrete_views.py"]
    validation --- comparison["对照实验与用例<br/>experiments/borrow_check.py<br/>experiments/cases.py"]
    validation --- entry["命令行与回归测试<br/>baseline_demo.py · tests/"]
```

## 语言与共享前端

两个检查器和具体解释器共享同一套抽象语法树（AST）。一个 `Program` 包含 `main` 的函数体和签名，以及外部函数声明。两个静态检查器还共用控制流图（CFG）的构造代码。它为不同作用域的同名变量分配不同的绑定 ID，并记录每个程序点属于哪条源语句、处在哪个求值阶段。因此，两个检查器即使给出不同的判定，也可以把诊断定位到原程序中相应的操作。[语言定义](../frontend/lab_ast.py) · [CFG 构造](../frontend/control_flow.py)

## 静态检查器

**Polonius Naive 是比较精度的基线。** 在它支持的整值签名片段上，`baseline/lowering.py` 把借用签发、访问、覆盖等操作记录为关系事实（facts）。`baseline/loan_analysis.py` 计算各程序点上哪些 origin 活跃、每个 origin 可能包含哪些借用（loan），据此报告冲突。[生成 facts](../baseline/lowering.py) · [关系求解](../baseline/loan_analysis.py)

**前向 Γ 检查器是本项目的主要实现。** 它独立维护每个可达程序点入口的符号状态 Γ。Γ 记录各绑定和临时槽的权限与值，以及这些值满足的逻辑约束。图中 Γ 下方的四个模块分别承担以下职责。

| 模块 | 与相邻模块的分工 |
|---|---|
| 有序指令与契约 | 前端检查签名中的权限需求和快照变量是否合法，再把源语句展开成按求值顺序排列的指令。例如，调用的各个实参先分别移动，随后才检查调用。单点转移按这个顺序解释指令。[指令](../state_analysis/refined_ir.py) · [签名规则](../state_analysis/contracts.py) |
| 逻辑权限树与单点转移 | 权限树用 Z3 项表示整数、pair 字段和数组元素的状态。单点转移决定一次操作怎样改变这棵树。例如，借出一个元素会更新对应槽和新引用的 loan 信息。调用点能否满足前置条件也在这一层检查。[权限树](../state_analysis/logical_tree.py) · [转移规则](../state_analysis/transfer.py) |
| 循环候选与不动点求解 | 求解器把一个点的出状态传给后继，在分支汇合处合并 Γ。循环头要同时覆盖初次进入和沿回边再次进入的状态。`loop_hints.py` 提供相关的整数阈值和守卫，求解器检验哪些候选谓词可以在循环中一直成立。[循环候选](../state_analysis/loop_hints.py) · [不动点求解](../state_analysis/solver.py) |
| 结果查询 | 分析结束后，调用方可以用 `slot_at` 查看某个程序点上的变量权限，用 `loans_at` 查看引用可能携带的 loan，用 `proves_at` 查询该点是否能推出一个比较条件。这些查询读取已经求得的 Γ。[查询接口](../state_analysis/results.py) |

## 运行与验证

`baseline_demo.py` 用于在一个程序上运行选定的检查器，`tests/` 保存回归用例。批量对照由 `experiments/borrow_check.py` 负责。它从用例集中取出程序，在共同支持的片段上比较 Γ 与 Naive 的接受情况，以观察两种静态分析的精度差异。[单程序入口](../baseline_demo.py) · [用例集](../experiments/cases.py) · [对照实验](../experiments/borrow_check.py)

具体解释器直接执行源 AST，每次借用都分配新的动态标记，在实际存储单元上检查访问。如果一个被 Γ 接受的程序在某组输入和遵守契约的外部函数实现下发生借用错误，这次执行就给出了带有输入和出错位置的反例。[具体解释器](../experiments/concrete.py) · [具体权限与契约](../experiments/concrete_views.py)
