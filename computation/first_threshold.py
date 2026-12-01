"""Certify the first global switch using the interval envelope from W=1."""
from argparse import ArgumentParser
from fractions import Fraction
from broom_phase import Phase


def first_transition(n):
    if n < 2:
        raise ValueError('at least two leaves are required')
    if n <= 4:
        return None
    phase = Phase(n)
    upper = 2
    while True:
        left = Fraction(max(1, upper // 2))
        phase.cover(left, Fraction(upper), list(range(1, n)))
        if phase.ties:
            return phase.ties[0]
        upper *= 2


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('n', type=int)
    args = parser.parse_args()
    result = first_transition(args.n)
    if result is None:
        print('The two-leaf head is optimal throughout W >= 1.')
    else:
        lo, hi, before, after = result
        print('head change', before+1, 'to', after+1)
        print(f'{lo} < W_first({args.n}) < {hi}')
        print('midpoint approximation', float((lo+hi)/2))
