"""Certified minimum of J¹ for arbitrary positive rational leaf weights.

Run: python3 minimum_brooms.py 2 4 20 25 --bits 40
After sorting, each possible head length takes a constant number of real
arithmetic operations. The exact score is specified by the sorted weights,
head length, head mass and weighted path length. A shared label order and a
head length encode a whole witness, without storing the same handle repeatedly.
"""
import argparse
from fractions import Fraction
from functools import cache
from heapq import nsmallest
import json

from arbitrary_weights import integer_weights, log_interval


def _scan(weights, bits, precision):
    ln = cache(lambda x: log_interval(x, precision))

    @cache
    def h(x):
        if x == 1:
            return (0, 0)
        lo, hi = ln(x)
        return x * lo, x * hi

    n, total = len(weights), sum(weights)
    total_lo, total_hi = h(total)
    leaf_lo = sum(h(w)[0] for w in weights)
    leaf_hi = sum(h(w)[1] for w in weights)
    outside_lo = outside_hi = 0
    head_mass = path_length = total
    two_lo, two_hi = ln(2)
    grid = 1 << (bits + 2)
    rows = []
    for i, lightest in enumerate(weights[:-1]):
        k = n - i
        head_lo, head_hi = h(head_mass)
        handle_lo = handle_hi = 0
        if i:
            handle_lo = max(0, total_lo - head_hi - outside_hi) / two_hi
            handle_hi = (total_hi - head_lo - outside_lo) / two_lo
        if lightest == weights[-1]:
            star_lo = star_hi = head_mass  # Equal child masses have normalized entropy 1.
        else:
            base_lo, base_hi = ln(k)
            star_lo = max(0, head_lo - (leaf_hi - outside_hi)) / base_hi
            star_hi = (head_hi - (leaf_lo - outside_lo)) / base_lo
        lo = max(Fraction(0), Fraction(handle_lo + star_lo) / path_length)
        hi = min(Fraction(1), Fraction(handle_hi + star_hi) / path_length)
        assert lo <= hi
        if hi - lo > Fraction(2, grid):
            return None  # Repeat with finer logarithms to meet the requested score width.
        interval = (Fraction((grid * lo).__floor__(), grid),
                    Fraction((grid * hi).__ceil__(), grid))
        rows.append({"head_length": k, "head_mass": head_mass,
                     "weighted_path_length": path_length, "interval": interval})
        lower, upper = h(lightest)
        outside_lo += lower
        outside_hi += upper
        head_mass -= lightest
        path_length += head_mass
    rows.reverse()
    return rows


def solve(weights, bits=32):
    """Return rigorous score enclosures of width at most 2**(-bits).

    An unresolved head may still lose after the precision is increased.
    certified_optimal_heads contains only heads proved no worse than all others.
    Repeated weights may give several labelled witnesses for the same head.
    """
    if type(bits) is not int or bits < 0:
        raise ValueError("bits must be a nonnegative integer")
    weights = list(weights)
    if any(isinstance(w, bool) for w in weights):
        raise ValueError("Use positive rational masses.")
    integral = integer_weights(weights)
    order = sorted(range(len(integral)), key=integral.__getitem__)
    ordered = [integral[i] for i in order]
    precision = 16 + (bits + sum(ordered).bit_length()) // 3
    while True:
        rows = _scan(ordered, bits, precision)
        if rows is not None:
            break
        precision *= 2

    best_upper = min(row["interval"][1] for row in rows)
    possible = [row["head_length"] for row in rows if row["interval"][0] <= best_upper]
    two_lowest = nsmallest(2, ((row["interval"][0], row["head_length"]) for row in rows))
    best_lower, first = two_lowest[0]
    certified = []
    for row in rows:
        k = row["head_length"]
        if k != first:
            competing_lower = best_lower
        elif len(two_lowest) > 1:
            competing_lower = two_lowest[1][0]
        else:
            certified.append(k)
            continue
        if row["interval"][1] <= competing_lower:
            certified.append(k)
    return {"bits": bits, "sorted_integer_weights": ordered,
            "sorted_leaf_labels": [j + 1 for j in order],
            "total_mass": sum(ordered),
            "exact_formula": ("h(x)=x ln(x); H=last k sorted weights; "
                              "A=(h(total)-h(head_mass)-sum_outside h(w))/ln(2)"
                              "+(h(head_mass)-sum_H h(w))/ln(k); J=A/weighted_path_length"),
            "minimum_interval": (best_lower, best_upper), "possible_optimal_heads": possible,
            "certified_optimal_heads": certified,
            "unique_head_proved": len(possible) == 1, "heads": rows}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("weights", nargs="+", help="Positive integers, fractions or decimal strings")
    parser.add_argument("--bits", type=int, default=32, help="Bound the score width by 2^-bits")
    args = parser.parse_args()
    try:
        result = solve(args.weights, args.bits)
    except (ValueError, ZeroDivisionError) as error:
        parser.error(str(error))
    print(json.dumps(result, default=str, ensure_ascii=False, indent=2))
