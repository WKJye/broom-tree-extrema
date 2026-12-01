"""Four exact sign checks locating the first skipped head. Standard Python 3."""
from fractions import Fraction as Q
from functools import lru_cache


def plus(a, b):
    return (a[0] + b[0], a[1] + b[1])


def minus(a, b):
    return (a[0] - b[1], a[1] - b[0])


def times(a, b):
    # All factors in this script have certified nonnegative endpoints.
    assert a[0] >= 0 and b[0] >= 0
    return (a[0] * b[0], a[1] * b[1])


def point(a):
    return (Q(a), Q(a))


def divide(a, b):
    assert b[0] > 0
    return times(a, (1/b[1], 1/b[0]))


@lru_cache(maxsize=None)
def short_log(x):
    assert 1 <= x <= 2
    z = (x-1)/(x+1)
    n = 24
    lo = 2*sum((z**(2*i+1)/(2*i+1) for i in range(n)), Q(0))
    remainder = 2*z**(2*n+1)/((2*n+1)*(1-z*z))
    return lo, lo+remainder


@lru_cache(maxsize=None)
def log_interval(x):
    x = Q(x)
    assert x >= 1
    power = 0
    while x >= 2:
        x /= 2
        power += 1
    return plus(times(point(power), short_log(Q(2))), short_log(x))


def H(s, w):
    return plus(times(point(s), log_interval(w)),
                times(point(w+s), log_interval(1+s/w)))


def T(s, w):
    a = minus(point(1), divide(log_interval(2), log_interval(s+1)))
    return divide(times(a, H(s, w)), point((s-1)*(w+Q(s, 2))))


def caterpillar(n, w):
    return divide(H(n-1, w), point((n-1)*(w+Q(n, 2))))


def positive(label, a, b, minimum):
    lo, hi = minus(a, b)
    assert lo > minimum
    print(f'{label}: lower bound > {minimum}; approximate difference {float((lo+hi)/2):.12g}')


if __name__ == '__main__':
    w = Q(45, 2)
    positive('T2 - T3 at W=45/2', T(2,w), T(3,w), Q(19,10**6))
    positive('caterpillar at n=24 minus T2 at W=45/2', caterpillar(24,w), T(2,w), Q(63,10**6))
    w = Q(23)
    positive('T3 - T2 at W=23', T(3,w), T(2,w), Q(20,10**6))
    positive('T3 minus caterpillar at n=25 at W=23', T(3,w), caterpillar(25,w), Q(764,10**6))
    # Optional refinement of the unique weight at which T2 equals T3.
    left = Q('22.733710878')
    right = Q('22.733710879')
    assert minus(T(2, left), T(3, left))[0] > 0
    assert minus(T(3, right), T(2, right))[0] > 0
    print('The unique root of T3 - T2 lies between 22.733710878 and 22.733710879.')
