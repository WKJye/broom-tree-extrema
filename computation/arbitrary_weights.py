"""Integer normalization and logarithm bounds for the sorted-broom solver."""
from decimal import Context, Decimal, ROUND_HALF_EVEN
from fractions import Fraction
from math import gcd, lcm


def integer_weights(weights):
    """Use scale invariance to produce coprime positive integer weights."""
    weights = list(weights)
    if any(isinstance(w, float) for w in weights):
        raise ValueError("Use an integer, Fraction or decimal/fraction string, not a float.")
    weights = [Fraction(w) for w in weights]
    if len(weights) < 2 or any(w <= 0 for w in weights):
        raise ValueError("At least two strictly positive weights are required.")
    denominator = lcm(*(w.denominator for w in weights))
    scaled = [w.numerator * (denominator // w.denominator) for w in weights]
    divisor = gcd(*scaled)
    return [w // divisor for w in scaled]


def log_interval(value, precision):
    """The two neighbours of a correctly rounded decimal natural logarithm."""
    context = Context(prec=precision, rounding=ROUND_HALF_EVEN)
    rounded = Decimal(value).ln(context=context)
    return Fraction(context.next_minus(rounded)), Fraction(context.next_plus(rounded))
