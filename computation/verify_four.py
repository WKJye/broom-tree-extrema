"""Independently enclose J¹ on each of the 26 unordered labelled four-leaf trees."""
from fractions import Fraction as F
from functools import cache
from itertools import product


def partitions(items):
    if not items:
        yield ()
        return
    first, *tail = items
    for blocks in partitions(tail):
        yield ((first,),) + blocks
        for pos, block in enumerate(blocks):
            yield blocks[:pos] + ((first,) + block,) + blocks[pos+1:]


@cache
def trees(labels):
    if len(labels) == 1:
        return (labels[0],)
    result = []
    for blocks in partitions(labels):
        if len(blocks) >= 2:
            result.extend(product(*(trees(block) for block in blocks)))
    return tuple(result)


def series(z, terms=25):
    """Enclose ln((1+z)/(1-z)); 0 <= z <= 1/3."""
    power = z
    total = F(0)
    for k in range(terms):
        total += 2 * power / (2*k + 1)
        power *= z*z
    return total, total + 2*power / ((2*terms + 1)*(1 - z*z))


@cache
def logarithm(x):
    # Write x = 2**e * y with 1 <= y < 2.
    e = x.bit_length() - 1
    near = series(F(x - (1 << e), x + (1 << e)))
    two = series(F(1, 3))
    return tuple(e * a + b for a, b in zip(two, near))


def score(tree, weights):
    """Compute mass, depth sum, and the two endpoints of the numerator by recursion."""
    if isinstance(tree, int):
        return weights[tree-1], 0, F(0), F(0)
    children = [score(t, weights) for t in tree]
    mass = sum(m for m, _, _, _ in children)
    path = mass + sum(b for _, b, _, _ in children)
    lower = mass*logarithm(mass)[0] - sum(m*logarithm(m)[1] for m, *_ in children)
    upper = mass*logarithm(mass)[1] - sum(m*logarithm(m)[0] for m, *_ in children)
    base_lo, base_hi = logarithm(len(children))
    # True local entropy is nonnegative.
    return (mass, path, max(F(0), lower)/base_hi + sum(a for _, _, a, _ in children),
            upper/base_lo + sum(a for _, _, _, a in children))


def check():
    candidates = trees((1, 2, 3, 4))
    assert len(candidates) == 26
    for weight, expected_head in [(21, 2), (25, 3), (50, 2), (8000, 3)]:
        scores = []
        for tree in candidates:
            _, depth, low, high = score(tree, [2, 4, 20, weight])
            scores.append((low / depth, high / depth, tree))
        scores.sort(key=lambda item: item[0])
        low, high, tree = scores[0]
        gap = min(x[0] for x in scores[1:]) - high
        shapes = {2: (1, (2, (3, 4))), 3: (1, (2, 3, 4))}
        assert gap > 0 and tree == shapes[expected_head]
        step = 10**10
        print(weight, expected_head, (low*step).__floor__(), (high*step).__ceil__(),
              (gap*step).__floor__())


if __name__ == '__main__':
    print('W head floor_min ceil_min gap_lower (last three columns in units of 1e-10)')
    check()
