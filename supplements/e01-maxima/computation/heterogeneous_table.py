"""Regenerate the E01 four-leaf table using all labelled trees and rational log bounds."""

from collections import defaultdict
from pathlib import Path

from verify_four import score, trees


def leaf_count(tree):
    return 1 if isinstance(tree, int) else sum(leaf_count(child) for child in tree)


def weight_shape(tree, weights):
    if isinstance(tree, int):
        return str(weights[tree - 1])
    return "(" + ",".join(sorted(weight_shape(child, weights) for child in tree)) + ")"


def root_signature(tree):
    return tuple(sorted(leaf_count(child) for child in tree))


def topology(tree):
    signature = root_signature(tree)
    if signature == (1, 3):
        internal_child = next(child for child in tree if not isinstance(child, int))
        return "Binary caterpillar" if len(internal_child) == 2 else "Binary root, ternary head"
    return {(2, 2): "Two binary cherries", (1, 1, 2): "Ternary root, binary cherry",
            (1, 1, 1, 1): "Four-leaf star"}[signature]


def calculate(heavy):
    weights = [1, 1, 22, heavy]
    groups = defaultdict(list)
    for tree in trees((1, 2, 3, 4)):
        _, depth, lo, hi = score(tree, weights)
        groups[topology(tree)].append((tree, lo / depth, hi / depth))
    classes = {}
    for key, entries in groups.items():
        lo = min(entry[1] for entry in entries)
        hi = min(entry[2] for entry in entries)
        cell = (10**6 * lo).__floor__()
        assert cell < 10**6 * lo <= 10**6 * hi < cell + 1
        classes[key] = (len(entries), cell)
    upper = min(entry[2] for entries in groups.values() for entry in entries)
    winning_shapes = {weight_shape(tree, weights) for entries in groups.values()
                      for tree, lo, _ in entries if lo <= upper}
    assert len(winning_shapes) == 1, winning_shapes
    print(f"W={heavy} winning weighted tree {winning_shapes.pop()}")
    return classes


if __name__ == "__main__":
    left, right = calculate(24), calculate(25)
    lines = [r"\begin{tabular}{lrrr}\hline",
             r"Shape & Placements & $W=24$ & $W=25$\\\hline"]
    for key in ["Binary caterpillar", "Binary root, ternary head", "Two binary cherries",
                "Ternary root, binary cherry", "Four-leaf star"]:
        count, value = left[key]
        assert right[key][0] == count
        lines.append(f"{key} & {count} & {value} & {right[key][1]}" + r"\\")
    lines.extend([r"\hline\end{tabular}", ""])
    dest = Path(__file__).resolve().parent.parent / "heterogeneous-table.tex"
    dest.write_text("\n".join(lines), encoding="utf-8")
