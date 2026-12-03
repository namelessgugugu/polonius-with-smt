"""Pretty-printer that renders AST nodes into the surface syntax of ``language.bnf``."""
from __future__ import annotations

from . import lab_ast as a


def format_data(data: a.DataType) -> str:
    if isinstance(data, a.IntType):
        return "int"
    if isinstance(data, a.IntArray):
        return f"int[{data.length}]"
    if isinstance(data, a.Array):
        if isinstance(data.element, a.IntType):
            return f"int[{data.length}]"
        return f"array<{format_data(data.element)}, {data.length}>"
    if isinstance(data, a.Pair):
        return f"pair<{format_data(data.first)}, {format_data(data.second)}>"
    raise TypeError(f"Unsupported data type: {data!r}")


def format_term(term: a.Term) -> str:
    if type(term) is int:
        return str(term)
    if isinstance(term, a.Var):
        return term.name
    if isinstance(term, a.Deref):
        return f"*{format_term(term.place)}"
    if isinstance(term, a.Field):
        base = format_term(term.place)
        if isinstance(term.place, a.Deref):
            base = f"({base})"
        return f"{base}.{term.index}"
    if isinstance(term, a.Index):
        base = format_term(term.place)
        if isinstance(term.place, a.Deref):
            base = f"({base})"
        return f"{base}[{format_term(term.index)}]"
    if isinstance(term, a.Len):
        return f"len({format_term(term.place)})"
    if isinstance(term, a.Add):
        return f"{format_term(term.left)} + {format_term(term.right)}"
    if isinstance(term, a.Sub):
        right = format_term(term.right)
        if isinstance(term.right, (a.Add, a.Sub)):
            right = f"({right})"
        return f"{format_term(term.left)} - {right}"
    raise TypeError(f"Unsupported term: {term!r}")


def format_predicate(pred: a.Predicate) -> str:
    if isinstance(pred, a.Compare):
        return f"{format_term(pred.left)} {pred.op} {format_term(pred.right)}"
    if isinstance(pred, a.ForAllIndex):
        return (
            f"forall {pred.index} in [{format_term(pred.lower)}, {format_term(pred.upper)}). "
            f"{format_predicate(pred.body)}"
        )
    raise TypeError(f"Unsupported predicate: {pred!r}")


def format_node(node: a.Node) -> str:
    if isinstance(node, a.Full):
        return "Full"
    if isinstance(node, a.Empty):
        return "Empty"
    if isinstance(node, a.Ready):
        return f"Ready({node.name})" if node.name is not None else "Ready()"
    if isinstance(node, a.PairNode):
        return f"Pair({format_node(node.first)}, {format_node(node.second)})"
    if isinstance(node, a.At):
        parts = [format_term(node.index), format_node(node.element)]
        if node.header:
            parts.append("header")
        return f"At({', '.join(parts)})"
    if isinstance(node, a.Arr):
        parts = [f"{node.index} ↦ {format_node(node.element)}"]
        if node.header:
            parts.append("header")
        if node.length is not None:
            parts.append(f"length = {node.length}")
        return f"Arr({', '.join(parts)})"
    if isinstance(node, a.When):
        return f"if {format_predicate(node.test)} then {format_node(node.yes)} else {format_node(node.no)}"
    raise TypeError(f"Unsupported permission node: {node!r}")


def format_value_type(mode: a.ValueType) -> str:
    if isinstance(mode, a.Own):
        base = f"own {format_data(mode.data)}"
    elif isinstance(mode, a.MutRef):
        base = f"&'{mode.lifetime} mut {format_data(mode.data)}"
    else:
        raise TypeError(f"Unsupported value type: {mode!r}")

    if mode.need is not None:
        return f"{base} ~ {format_node(mode.need)}"
    if mode.fields is not None:
        paths = ", ".join("".join(f".{step}" for step in path) for path in sorted(mode.fields))
        return f"{base}@{{{paths}}}"
    return base


def format_rhs(rhs: a.Rhs) -> str:
    if isinstance(rhs, a.Borrow):
        return f"&mut {format_term(rhs.place)}"
    if isinstance(rhs, a.Reborrow):
        return f"reborrow({format_term(rhs.place)}, {format_node(rhs.need)})"
    if isinstance(rhs, a.Call):
        args = ", ".join(arg.name for arg in rhs.args)
        return f"{rhs.function}({args})"
    return format_term(rhs)


def format_invariant(spec: a.LoopInvariant) -> str:
    slots = ", ".join(f"{name} ~ {format_node(need)}" for name, need in spec.slots)
    text = f"invariant({slots})"
    if spec.conditions:
        conds = ", ".join(format_predicate(pred) for pred in spec.conditions)
        text += f" where {conds}"
    return text


def format_stmt(stmt: a.Stmt, indent: int = 0) -> str:
    pad = " " * indent
    if isinstance(stmt, a.Let):
        mut = "mut " if stmt.mutable else ""
        return f"{pad}let {mut}{stmt.name} = {format_rhs(stmt.value)};"
    if isinstance(stmt, a.Assign):
        return f"{pad}{format_term(stmt.target)} = {format_rhs(stmt.value)};"
    if isinstance(stmt, a.Call):
        return f"{pad}{format_rhs(stmt)};"
    if isinstance(stmt, a.If):
        lines = [f"{pad}if {format_predicate(stmt.condition)} {{"]
        for child in stmt.then_body:
            lines.append(format_stmt(child, indent + 4))
        if stmt.else_body:
            lines.append(f"{pad}}} else {{")
            for child in stmt.else_body:
                lines.append(format_stmt(child, indent + 4))
        lines.append(f"{pad}}}")
        return "\n".join(lines)
    if isinstance(stmt, a.While):
        header = f"{pad}while {format_predicate(stmt.condition)}"
        if stmt.invariant is not None:
            header += f" {format_invariant(stmt.invariant)}"
        lines = [f"{header} {{"]
        for child in stmt.body:
            lines.append(format_stmt(child, indent + 4))
        lines.append(f"{pad}}}")
        return "\n".join(lines)
    raise TypeError(f"Unsupported statement: {stmt!r}")


def _format_contract(sig: a.Signature) -> str:
    clauses = []
    if sig.requires:
        clauses.append("requires " + ", ".join(format_predicate(pred) for pred in sig.requires))
    if sig.ensures:
        clauses.append("ensures " + ", ".join(format_predicate(pred) for pred in sig.ensures))
    return (" " + " ".join(clauses)) if clauses else ""


def format_signature(sig: a.Signature, name: str = "main", *, extern: bool = False) -> str:
    binders = f"<{', '.join(f'\'{lt}' for lt in sig.lifetimes)}>" if sig.lifetimes else ""
    params = ", ".join(f"{param.name}: {format_value_type(param.mode)}" for param in sig.params)
    result = format_value_type(sig.result) if sig.result is not None else "void"
    contract = _format_contract(sig)
    if extern:
        prefix = f"for{binders} " if binders else ""
        return f"extern {name}: {prefix}fn({params}) -> {result}{contract};"
    return f"fn {name}{binders}({params}) -> {result}{contract}"


def format_program(program: a.Program) -> str:
    """Format a complete ``Program`` AST into readable surface syntax."""
    lines = [format_signature(decl.signature, decl.name, extern=True) for decl in program.externs]
    if lines:
        lines.append("")
    lines.append(f"{format_signature(program.main, 'main')} {{")
    for stmt in program.body:
        lines.append(format_stmt(stmt, indent=4))
    if program.return_value is not None:
        lines.append(f"    return {format_rhs(program.return_value)};")
    else:
        lines.append("    return;")
    lines.append("}")
    return "\n".join(lines)
