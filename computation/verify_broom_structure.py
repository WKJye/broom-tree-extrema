"""Independent finite checks for the arbitrary-positive-leaf-weight broom theorem.

The degree checks use the actual positive block masses on the exposed two-level
tree. The global checks enumerate unordered labelled trees, including nonbinary
ones, and certify that every minimizer in the listed instances is a sorted broom.
All score comparisons use integer arithmetic with outward rational error bounds.
"""
from fractions import Fraction
from functools import cache
from random import Random

from minimum_brooms import solve
from verify_four import logarithm, trees


SCALE = 1 << 64


@cache
def entropy_cost(masses):
    """Outward endpoints of the local entropy numerator, in units of 1/SCALE."""
    total = sum(masses)
    low, high = logarithm(total)
    low *= total
    high *= total
    for mass in masses:
        lo, hi = logarithm(mass)
        low -= mass * hi
        high -= mass * lo
    base_low, base_high = logarithm(len(masses))
    lower = max(0, low) * SCALE / base_high
    upper = high * SCALE / base_low
    return lower.__floor__(), upper.__ceil__()


def check_chord(outer, inner):
    """Strictly separate the parent/child cost from the matched-mass chord."""
    blocks = tuple(sorted(outer + inner))
    total, child, lightest = sum(blocks), sum(inner), blocks[0]
    parent_low, _ = entropy_cost(tuple(sorted((*outer, child))))
    child_low, _ = entropy_cost(tuple(sorted(inner)))
    _, star_high = entropy_cost(blocks)
    _, one_handle_high = entropy_cost((lightest, total-lightest))
    _, head_high = entropy_cost(blocks[1:])
    observed_lower = (total-lightest) * (parent_low + child_low)
    chord_upper = ((total-lightest-child) * star_high
                   + child * (one_handle_high + head_high))
    assert observed_lower > chord_upper, (outer, inner)


def check_local():
    rng = Random(19413)
    count = 0
    for d in (3, 4, 5, 8, 16, 40):
        for q in (2, 3, 4, 7, 19):
            unit_outer, unit_inner = [1] * (d-1), [1] * q
            cases = [(unit_outer, unit_inner),
                     ([10**6] + unit_outer[1:], unit_inner),
                     (unit_outer, [10**6] + unit_inner[1:]),
                     ([713] + unit_outer[1:], [8171] + unit_inner[1:])]
            for _ in range(4):
                cases.append(([rng.randint(1, 45) for _ in range(d-1)],
                              [rng.randint(1, 71) for _ in range(q)]))
            for outer, inner in cases:
                check_chord(outer, inner)
                count += 1
    return count


def broom_pattern(tree, weights):
    """Return the handle (shallow to deep) and the sorted head, or None."""
    handle = []
    while not all(isinstance(x, int) for x in tree):
        if len(tree) != 2:
            return None
        leaves = [x for x in tree if isinstance(x, int)]
        if len(leaves) != 1:
            return None
        handle.append(weights[leaves[0]-1])
        tree = next(x for x in tree if not isinstance(x, int))
    return tuple(handle), tuple(sorted(weights[x-1] for x in tree))


def check_global(weights):
    labels = tuple(range(1, len(weights)+1))
    ordered = tuple(sorted(weights))

    @cache
    def measure(tree):
        if isinstance(tree, int):
            return weights[tree-1], 0, 0, 0
        children = [measure(x) for x in tree]
        masses = tuple(sorted(mass for mass, _, _, _ in children))
        mass = sum(masses)
        lo, hi = entropy_cost(masses)
        return (mass, mass + sum(x[1] for x in children),
                lo + sum(x[2] for x in children), hi + sum(x[3] for x in children))

    sorted_heads = {}
    competitors = []
    for tree in trees(labels):
        _, depth, low, high = measure(tree)
        interval = (Fraction(low, depth), Fraction(high, depth))
        pattern = broom_pattern(tree, weights)
        if pattern is None or pattern[0] + pattern[1] != ordered:
            competitors.append(interval[0])
        else:
            head = len(pattern[1])
            if head in sorted_heads:
                # Relabellings at tied weights must have exactly the same enclosure.
                assert sorted_heads[head][0] == interval
                sorted_heads[head][1] += 1
            else:
                sorted_heads[head] = [interval, 1]
    assert set(sorted_heads) == set(range(2, len(weights)+1))
    best = min(sorted_heads, key=lambda k: sorted_heads[k][0][1])
    best_upper = sorted_heads[best][0][1]
    assert best_upper < min(competitors)
    assert all(k == best or best_upper < interval[0]
               for k, (interval, _) in sorted_heads.items())
    scan = solve(weights, bits=40)
    assert scan["possible_optimal_heads"] == scan["certified_optimal_heads"] == [best]
    for row in scan["heads"]:
        lo, hi = row["interval"]
        independent, _ = sorted_heads[row["head_length"]]
        assert lo * SCALE <= independent[1] and independent[0] <= hi * SCALE
    measure.cache_clear()
    return len(trees(labels)), best, sorted_heads[best][1]


if __name__ == '__main__':
    checked = check_local()
    print(f'{checked} strict chord inequalities certified by rational enclosures.')
    tested = 0
    for weights in [(2, 4, 20, 25), (7, 4, 12, 1, 7),
                    (11, 2, 5, 17, 8, 1), (3, 3, 1, 4, 5, 11, 17)]:
        count, head, winners = check_global(weights)
        tested += count
        print(f'{weights}: {count} trees, sorted head {head}, {winners} labelled minimizers.')
    print(f'{tested} complete unordered labelled trees checked across four instances.')
