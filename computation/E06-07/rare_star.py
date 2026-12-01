"""Checks and probabilities for the rare-mutation marked-star limit."""

from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "E07-2"))
from verify_balance import Tree, anchored_distance, evenness, normalize, pair_sums


def equal_atom(relative_rate, intensity, cutoff=2000):
    """P(at least two families and all their sizes equal) and a series tail bound."""
    with localcontext() as ctx:
        ctx.prec = 48
        rate, lam = Decimal(relative_rate), Decimal(intensity)
        if rate <= 0 or lam <= 0 or cutoff < 1:
            raise ValueError("positive rate, intensity and cutoff required")
        q = 1 / (1 + rate)
        tail_mass = Decimal(1)
        subtotal = Decimal(0)
        for k in range(1, cutoff + 1):
            v = lam * q
            subtotal += v.exp() - 1 - v
            tail_mass *= Decimal(k) / (k + 1 / rate)
            q *= Decimal(k) / (k + 1 + 1 / rate)
        tail_bound = (-lam + lam * q).exp() * lam**2 * q * tail_mass / 2
        return (-lam).exp() * subtotal, tail_bound


def check_stars():
    checks = 0
    for masses in ((1,), (1, 1), (1, 4), (1, 2, 5), (3, 3, 3, 3)):
        leaves = range(1, len(masses) + 1)
        s = sum(masses)
        pairs = list(combinations(zip(leaves, masses), 2))
        h = sum(a * b for (_, a), (_, b) in pairs)
        g = sum(a * b * evenness(Fraction(a), Fraction(b)) for (_, a), (_, b) in pairs)
        for size in (2 * s, 100 * s, 10000 * s):
            eps = Fraction(s, size)
            p = normalize({0: size - s, **dict(zip(leaves, masses))})
            for length in ({i: 1 for i in leaves}, {i: size**i for i in leaves}):
                tree = Tree({0: None, **{i: 0 for i in leaves}}, length)
                num, den = pair_sums(tree, p, "averaged")
                split = Fraction(0)
                for (i, a), (j, b) in pairs:
                    kernel = sum(w * anchored_distance(tree, i, j, z) for z, w in p.items())
                    assert 1 - eps <= kernel <= 1
                    split += p[i] * p[j] * kernel
                assert den == (1 - sum(w**3 for w in p.values())) / 3
                assert (1 - eps) * h <= size**2 * split <= h
                assert (1 - eps) * g <= size**2 * num <= g
                assert s * (1 - eps) <= size * den <= s
                assert num <= split <= den
                if h:
                    assert (num == split) == (len(set(masses)) == 1)
                else:
                    assert num == split == 0
                checks += 1
    return checks


if __name__ == "__main__":
    print(f"{check_stars()} exact star checks")
    lam = Decimal(2)
    no_fork = (-lam).exp() * (1 + lam)
    print(f"P(C=NA) = {no_fork:.9f}")
    print("relative_rate  P(C=1)     P(C=1 | fork)  series tail upper bound")
    for rate in ("0.5", "1", "2", "4"):
        atom, tail = equal_atom(rate, lam)
        print(f"{rate:>13}  {atom:.7f}  {atom / (1-no_fork):.7f}       {tail:.2E}")
