"""Enclose the last global transition, for any finite n >= 5.

Use Python 3.11+ and ordinary execution (assertions enabled).
python3 last_threshold.py 100 --digits 10
The logarithms of positive integers are enclosed using Decimal.ln's specified
correct rounding. All subsequent arithmetic uses integers or exact rationals.
"""
from argparse import ArgumentParser
from decimal import Decimal, localcontext
from fractions import Fraction
from functools import lru_cache


@lru_cache(maxsize=60000)
def scaled_log(x, digits):
    if x == 1:
        return (0, 0)
    with localcontext() as ctx:
        ctx.prec = digits + len(str(x.bit_length())) + 8
        rounded = Decimal(x).ln()
        scale = 10 ** digits
        low = Fraction(rounded.next_minus()) * scale
        high = Fraction(rounded.next_plus()) * scale
    return low.numerator // low.denominator, -(-high.numerator // high.denominator)


def comparisons(n, w, digits):
    """Yield (head size, comparison with the caterpillar) using strict bounds."""
    m = n - 1
    p, q = w.as_integer_ratio()
    log_p = scaled_log(p, digits)
    log_q = scaled_log(q, digits)
    log_two = scaled_log(2, digits)

    def entropy(j):
        z = p + q * j
        lo, hi = scaled_log(z, digits)
        return (z*lo - p*log_p[1] - q*j*log_q[1],
                z*hi - p*log_p[0] - q*j*log_q[0])

    h_m_low, h_m_high = entropy(m)
    assert h_m_low > 0
    for s in range(2, n):
        head_log_low, head_log_high = scaled_log(s+1, digits)
        h_low, h_high = entropy(s)
        assert h_low > 0 and head_log_low > log_two[1]
        a = (s-1) * (2*p + q*s)
        b = m * (2*p + q*n)
        upper = a*head_log_high*h_m_high - b*(head_log_low-log_two[1])*h_low
        if upper < 0:
            yield s+1, -1
            continue
        lower = a*head_log_low*h_m_low - b*(head_log_high-log_two[0])*h_high
        yield s+1, (1 if lower > 0 else 0)


def caterpillar_status(n, w, digits):
    """-1: strictly beaten; +1: strictly beats all; 0: precision undecided."""
    uncertain = False
    for _, sign in comparisons(n, w, digits):
        if sign < 0:
            return -1
        uncertain |= (sign == 0)
    return 0 if uncertain else 1


def last_threshold(n, digits=8):
    if n < 5 or digits < 0:
        raise ValueError('n must be >= 5 and digits must be nonnegative')
    lo = Fraction(1)
    # 4n(1+ln n) is a strict sufficient upper bound by the criterion in the note.
    hi = Fraction(4*n*(1+n.bit_length()))
    precision = 2*len(str(n)) + digits + 25
    assert caterpillar_status(n, lo, precision) == -1
    assert caterpillar_status(n, hi, precision) == 1
    while hi - lo > Fraction(1, 10**digits):
        mid = (lo + hi) / 2
        status = caterpillar_status(n, mid, precision)
        if status == 0:
            # A rational test point could coincide exactly with the transition.
            # At most one of these distinct points is that transition.
            alternate = (lo + mid) / 2
            status = caterpillar_status(n, alternate, precision)
            if status == 0:
                precision *= 2
                continue
            mid = alternate
        if status < 0:
            lo = mid
        else:
            hi = mid
    return lo, hi


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('n', type=int)
    parser.add_argument('--digits', type=int, default=8)
    args = parser.parse_args()
    a, b = last_threshold(args.n, args.digits)
    print(f'{a} < W_last({args.n}) < {b}')
    with localcontext() as ctx:
        ctx.prec = len(str(args.n)) + args.digits + 10
        print('midpoint approximation', Decimal((a+b).numerator) /
              (2*Decimal((a+b).denominator)))
    competitors = [k for k, sign in comparisons(args.n, a, 2*len(str(args.n)) + args.digits + 25)
                   if sign <= 0]
    print('possible head sizes tied with head 2 at the last transition:', *competitors)
