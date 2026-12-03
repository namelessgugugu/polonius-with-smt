"""Backward-compatible entry point; prefer ``python -m demo`` for new usage."""
from demo import (
    EXAMPLES,
    affine,
    array,
    branch,
    guard,
    loop,
    main,
    pair_split,
    partial_reborrow,
    reborrow_snapshot,
    return_left,
    take_at,
)

__all__ = [
    "EXAMPLES",
    "affine",
    "array",
    "branch",
    "guard",
    "loop",
    "main",
    "pair_split",
    "partial_reborrow",
    "reborrow_snapshot",
    "return_left",
    "take_at",
]

if __name__ == "__main__":
    main()
