"""Cross-check the E01 programs using the original independent partition enumerator."""

from fractions import Fraction
from itertools import combinations_with_replacement

from arbitrary_weights import clades, solve
from perfect_balance import perfect_balance_tree
from verify_four import logarithm, score, trees


def inspect(tree, weights):
    """Return mass, descendant leaf identifiers and recursive equality of child masses."""
    if isinstance(tree, int):
        return weights[tree - 1], [tree], True
    children = [inspect(child, weights) for child in tree]
    masses = [child[0] for child in children]
    labels = [label for _, child_labels, _ in children for label in child_labels]
    return sum(masses), labels, len(set(masses)) == 1 and all(child[2] for child in children)


def check_merge_search():
    for n in range(2, 6):
        labels = tuple(range(1, n + 1))
        candidates = trees(labels)
        instances = feasible = 0
        for weights in combinations_with_replacement(range(1, 5), n):
            instances += 1
            expected = any(inspect(tree, weights)[2] for tree in candidates)
            witness = perfect_balance_tree(weights)
            assert (witness is not None) == expected, weights
            if witness is not None:
                mass, seen, balanced = inspect(witness, weights)
                assert mass == sum(weights) and tuple(sorted(seen)) == labels and balanced
                feasible += 1
        print(f"n={n} trees={len(candidates)} weight_multisets={instances} feasible={feasible}")
    scaled = (Fraction(1, 7),) * 3 + (Fraction(3, 7),)
    assert inspect(perfect_balance_tree(scaled), scaled)[2]
    assert perfect_balance_tree([1, 2, 3]) is None  # integral reciprocals 6, 3, 2


def binary(tree):
    return isinstance(tree, int) or (len(tree) == 2 and all(binary(child) for child in tree))


def check_low_entropy():
    weights = (1, 2, 3, 1000)
    total = sum(weights)
    # Enclose H_2 from above and 1 - ln(2)/ln(3) from below.
    entropy_numerator = total * logarithm(total)[1] - sum(w * logarithm(w)[0] for w in weights)
    assert entropy_numerator / (total * logarithm(2)[0]) <= 1 - logarithm(2)[1] / logarithm(3)[0]
    candidates = [(tree, score(tree, weights)) for tree in trees((1, 2, 3, 4))]
    min_depth = min(depth for tree, (_, depth, _, _) in candidates if binary(tree))
    best_low = max(lo / depth for _, (_, depth, lo, _) in candidates)
    possible = {tree for tree, (_, depth, _, hi) in candidates if hi / depth >= best_low}
    shortest = {tree for tree, (_, depth, _, _) in candidates if binary(tree) and depth == min_depth}
    assert possible == shortest and all(4 in tree for tree in shortest)
    print(f"low entropy {weights}: binary minimum depth={min_depth}, maximizing trees={len(shortest)}")


def check_ratio_certificates():
    for weights in [(1, 1, 1, 3), (2, 4, 20, 25), (1, 2, 3, 1000)]:
        result = solve(weights, bits=40)
        entries = []
        for tree in trees(tuple(range(1, len(weights) + 1))):
            _, depth, low, high = score(tree, weights)
            entries.append((clades(tree), low / depth, high / depth))
        for direction, extreme in [('minimum', min), ('maximum', max)]:
            data = result[direction]
            lo, hi = data["interval"]
            # Intersect separate rational enclosures with the universal bounds.
            lo_enum = max(Fraction(0), extreme(row[1] for row in entries))
            hi_enum = min(Fraction(1), extreme(row[2] for row in entries))
            assert lo <= lo_enum <= hi_enum <= hi, (weights, direction)
            target = clades(data["witness"])
            own = [(a, b) for keys, a, b in entries if keys == target]
            others = [(a, b) for keys, a, b in entries if keys != target]
            assert len(own) == 1 and others
            independent_strict = (own[0][1] < min(a for a, _ in others) if direction == "minimum"
                                  else own[0][0] > max(b for _, b in others))
            if data["true_unique_proved"]:
                assert independent_strict, (weights, direction)
            print(f"{weights} {direction} [{lo}, {hi}] unique_certified={data['true_unique_proved']}")
        if weights == (1, 1, 1, 3):
            assert result["maximum"]["interval"][1] == 1
            assert inspect(result["maximum"]["witness"], weights)[2]


if __name__ == "__main__":
    check_merge_search()
    check_low_entropy()
    check_ratio_certificates()
