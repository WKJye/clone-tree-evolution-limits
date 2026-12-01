"""Moment enclosures for the Poisson star limit of a rare-mutation clone tree.

Run: python3 rare_moments.py --intensity 1 --growth-ratio 1 --max-count 6 --max-size 30
The early time of each mutation is mixed out. The number of child clones is
Poisson(intensity) and their positive sizes have mass B(k, 1 + 1/a) / a,
where a is the mutant-to-founder birth-rate ratio. Singleton trees score zero.
"""

import argparse
from dataclasses import dataclass
from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR, localcontext
from fractions import Fraction


ZERO = Fraction(0)
ONE = Fraction(1)
PRECISION = 34


@dataclass(frozen=True)
class ConditionalMoments:
    count: int
    kept_mass: Fraction
    kept_first: tuple
    kept_second: tuple


@dataclass(frozen=True)
class MomentBounds:
    omitted_probability: tuple
    mean: tuple
    second_moment: tuple
    variance: tuple
    by_count: tuple


def clone_probabilities(growth_ratio, max_size):
    q = ONE / (1 + growth_ratio)
    weights = []
    for k in range(1, max_size + 1):
        weights.append(q)
        q *= k / (k + 1 + ONE / growth_ratio)
    return weights


def decimal_fraction(x):
    return Decimal(x.numerator) / Decimal(x.denominator)


def log_enclosures(limit):
    with localcontext() as ctx:
        ctx.prec = PRECISION
        zeros = Decimal(0), Decimal(0)
        logs = [zeros, zeros]
        for n in range(2, limit + 1):
            value = Decimal(n).ln()  # Correctly rounded to nearest.
            logs.append((value.next_minus(), value.next_plus()))
        return logs


def poisson_zero(intensity):
    if intensity == 0:
        return ONE, ONE
    with localcontext() as ctx:
        ctx.prec = PRECISION
        ctx.rounding = ROUND_CEILING
        lower_arg = decimal_fraction(intensity).copy_negate()
        ctx.rounding = ROUND_FLOOR
        upper_arg = decimal_fraction(intensity).copy_negate()
        low = lower_arg.exp().next_minus()
        high = upper_arg.exp().next_plus()
        return max(ZERO, Fraction(low)), min(ONE, Fraction(high))


def convolution_factors(weights, logs, side):
    with localcontext() as ctx:
        ctx.prec = PRECISION
        ctx.rounding = (ROUND_FLOOR, ROUND_CEILING)[side]
        factors = []
        for k, q in enumerate(weights, 1):
            prob = decimal_fraction(q)
            ell = k * logs[k][side]
            factors.append((k, prob, prob * ell, prob * ell * ell))
        return factors


def advance(previous, factors, side):
    """Convolve probability, first and second raw L-mass for each total size."""
    with localcontext() as ctx:
        ctx.prec = PRECISION
        ctx.rounding = (ROUND_FLOOR, ROUND_CEILING)[side]
        following = [[Decimal(0)] * 3 for _ in range(len(previous) + len(factors))]
        for s, (p, first, second) in enumerate(previous):
            if p == 0:
                continue
            for k, q, ql, qll in factors:
                values = following[s + k]
                values[0] += q * p
                values[1] += q * first + ql * p
                values[2] += q * second + 2 * ql * first + qll * p
        return following


def kept_moment_pair(lo, hi, logs, m, kept):
    """Form E[((ln S - L/S)/ln m)^j; all sizes <= B | M=m], j=1,2."""
    if m < 2:
        return (ZERO, ZERO), (ZERO, ZERO)
    first_lo = first_hi = second_lo = second_hi = ZERO
    for s in range(m, len(lo)):
        a, b = map(Fraction, logs[s])
        p, v, w = map(Fraction, lo[s])
        pp, vv, ww = map(Fraction, hi[s])
        first_lo += a * p - vv / s
        first_hi += b * pp - v / s
        second_lo += a * a * p - 2 * b * vv / s + w / (s * s)
        second_hi += b * b * pp - 2 * a * v / s + ww / (s * s)
    base_lo, base_hi = map(Fraction, logs[m])
    first = max(ZERO, first_lo / base_hi), min(kept, first_hi / base_lo)
    second = max(ZERO, second_lo / base_hi**2), min(kept, second_hi / base_lo**2)
    return first, second


def rare_moments(intensity=1, growth_ratio=1, max_count=6, max_size=30):
    """Calculate rigorous unconditional moment intervals and per-count kept integrals.

    Parameters accept integers, rational strings or Fraction objects. Cutoffs
    are nonnegative for count and positive for clone size. For every m, the
    recorded integrals include the probability that all m sizes meet the cutoff.
    """
    intensity, growth_ratio = Fraction(intensity), Fraction(growth_ratio)
    if intensity < 0 or growth_ratio <= 0 or max_count < 0 or max_size < 1:
        raise ValueError("require intensity >= 0, growth ratio > 0, max count >= 0 and max size >= 1")
    weights = clone_probabilities(growth_ratio, max_size)
    kept_one = sum(weights, ZERO)
    logs = log_enclosures(max(max_size, max_count * max_size))
    factors = [convolution_factors(weights, logs, side) for side in (0, 1)]
    grids = [[(Decimal(1), Decimal(0), Decimal(0))] for _ in range(2)]
    zero_lo, zero_hi = poisson_zero(intensity)
    count_weight = ONE  # P(M=m) / P(M=0)
    kept_weight = ZERO
    mixture = [[ZERO, ZERO], [ZERO, ZERO]]
    rows = []
    for m in range(max_count + 1):
        if m:
            grids = [advance(grids[i], factors[i], i) for i in (0, 1)]
            count_weight *= intensity / m
        kept = kept_one ** m
        first, second = kept_moment_pair(*grids, logs, m, kept)
        rows.append(ConditionalMoments(m, kept, first, second))
        kept_weight += count_weight * kept
        for total, (low, high) in zip(mixture, (first, second)):
            total[0] += count_weight * low
            total[1] += count_weight * high

    omitted = (max(ZERO, 1 - zero_hi * kept_weight), min(ONE, 1 - zero_lo * kept_weight))
    # Every one-child tree scores 0, even when it was excluded by a cutoff.
    zero_outside = intensity * (1 - kept_one) if max_count else intensity
    first, second = [
        (zero_lo * low, min(ONE, 1 - zero_lo * (kept_weight + zero_outside - high)))
        for low, high in mixture
    ]
    variance = (max(ZERO, second[0] - first[1]**2),
                min(Fraction(1, 4), second[1] - first[0]**2))
    return MomentBounds(omitted, first, second, variance, tuple(rows))


def format_bounds(pair):
    scale = 10**12
    lo, hi = (x * scale for x in pair)
    endpoints = lo.numerator // lo.denominator, -(-hi.numerator // hi.denominator)
    return "[" + ", ".join(f"{x // scale}.{x % scale:012d}" for x in endpoints) + "]"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--intensity", type=Fraction, default=ONE, help="limiting mean number of mutations")
    parser.add_argument("--growth-ratio", type=Fraction, default=ONE, help="mutant / founder birth rate")
    parser.add_argument("--max-count", type=int, default=6, help="maximum included mutation count")
    parser.add_argument("--max-size", type=int, default=30, help="maximum included size of each clone")
    parser.add_argument("--by-count", action="store_true", help="also give bounds conditional on each M=m")
    args = parser.parse_args()
    try:
        result = rare_moments(args.intensity, args.growth_ratio, args.max_count, args.max_size)
    except ValueError as exc:
        parser.error(str(exc))
    print(f"Poisson star limit: intensity={args.intensity} growth_ratio={args.growth_ratio}"
          f" max_count={args.max_count} max_size={args.max_size}")
    for label in ("omitted_probability", "mean", "second_moment", "variance"):
        print(f"{label}={format_bounds(getattr(result, label))}")
    if args.by_count:
        for row in result.by_count:
            outside = 1 - row.kept_mass
            adjusted = outside if row.count >= 2 else ZERO
            first = row.kept_first[0], row.kept_first[1] + adjusted
            second = row.kept_second[0], row.kept_second[1] + adjusted
            print(f"m={row.count} size_omission={format_bounds((outside, outside))}"
                  f" mean={format_bounds(first)} second_moment={format_bounds(second)}")
    print("Intervals include probability omitted by both cutoffs and outward numerical rounding.")


if __name__ == "__main__":
    main()
