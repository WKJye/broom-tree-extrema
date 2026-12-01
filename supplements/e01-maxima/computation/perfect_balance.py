"""Decide whether a prescribed positive rational leaf multiset attains J¹ = 1.

Run `python3 perfect_balance.py 1 1 1 3` to print one witness. A leaf
is its one-based input index; an internal node is a tuple of its children.
The command-line representation uses JSON arrays for the internal nodes.
"""

from __future__ import annotations

import argparse
from decimal import Decimal
from fractions import Fraction
import json
from typing import Iterable, Union


Tree = Union[int, tuple["Tree", ...]]


def perfect_balance_tree(weights: Iterable[int | str | Decimal | Fraction]) -> Tree | None:
    """Return one equally split tree or None, using exact rational arithmetic.

    A successful forest starts with the input leaves. A block of mass S/q
    records the integer q, where S is the total mass. Merging k blocks with
    the same q produces a block with denominator q/k. The branching search
    has at most 2**(n-1) visited states and polynomial work per state.
    """
    masses = []
    for value in weights:
        if not isinstance(value, (int, str, Decimal, Fraction)) or isinstance(value, bool):
            raise TypeError("use integers, fractions, decimals, or exact numeric strings")
        mass = Fraction(value)
        if mass <= 0:
            raise ValueError("all leaf weights must be positive")
        masses.append(mass)
    if len(masses) < 2:
        raise ValueError("J¹ requires at least two leaves")

    total = sum(masses)
    blocks: list[tuple[int, Tree]] = []
    for index, mass in enumerate(masses, start=1):
        reciprocal = total / mass
        if reciprocal.denominator != 1:
            return None
        blocks.append((reciprocal.numerator, index))

    blocks.sort(key=lambda block: block[0], reverse=True)
    pending = [blocks]
    while pending:
        forest = pending.pop()
        if len(forest) == 1:
            return forest[0][1]
        denominator = forest[0][0]
        multiplicity = sum(q == denominator for q, _ in forest)
        # The lightest leaf's siblings must also have its mass and hence are
        # all leaves in the contracted tree. Equal-mass blocks are exchangeable.
        for arity in range(2, multiplicity + 1):
            if denominator % arity:
                continue
            children = tuple(tree for _, tree in forest[:arity])
            merged = (denominator // arity, children)
            remaining = forest[arity:] + [merged]
            remaining.sort(key=lambda block: block[0], reverse=True)
            pending.append(remaining)
    return None


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("weights", nargs="+", help="positive exact weights, e.g. 1 3/2 0.5")
    args = parser.parse_args()
    try:
        witness = perfect_balance_tree(args.weights)
    except (ValueError, ZeroDivisionError) as error:
        parser.error(str(error))
    print(json.dumps({"attains_one": witness is not None, "tree": witness, "leaf_index_base": 1}))
