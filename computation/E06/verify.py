"""Independent finite checks for the formulas in the E06 notes."""

from collections import defaultdict
from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import product
from math import comb, exp, factorial, log

from finite_law import Node, Rates, enumerate_law, neutral_pure_birth_zero_atom, score_bounds
from rare_moments import rare_moments


def labelled_histories(cells, mutation):
    """Enumerate actual parent cells and marked birth edges, before merging clones."""
    by_tree = defaultdict(Fraction)
    masks = range(1 << (cells - 1))
    for parents in product(*(range(newborn) for newborn in range(1, cells))):
        for mask in masks:
            clone_of = [0]
            counts = [1]
            children = [[]]
            for step, parent in enumerate(parents):
                parent_clone = clone_of[parent]
                if mask & (1 << step):
                    newborn_clone = len(counts)
                    children[parent_clone].append(newborn_clone)
                    counts.append(1)
                    children.append([])
                else:
                    newborn_clone = parent_clone
                    counts[parent_clone] += 1
                clone_of.append(newborn_clone)

            def tree_at(i):
                return Node(counts[i], tuple(sorted(tree_at(j) for j in children[i])))

            marks = len(counts) - 1
            weight = mutation**marks * (1 - mutation)**(cells - 1 - marks)
            if weight:
                by_tree[tree_at(0)] += weight / factorial(cells - 1)
    return by_tree


def verify_finite():
    for n in range(1, 7):
        for u in (Fraction(0), Fraction(1, 3), Fraction(1)):
            rates = Rates(Fraction(1), Fraction(0), Fraction(1), Fraction(0), u)
            hit, extinct, stalled, unresolved = enumerate_law(n, n - 1, rates)
            assert extinct == stalled == unresolved == 0
            assert hit == labelled_histories(n, u)
            zero_mass = sum(p for tree, p in hit.items() if score_bounds(tree)[1] == 0)
            assert zero_mass == neutral_pure_birth_zero_atom(n, u)

    # Check every terminal tree before conditioning. The likelihood ratio
    # stays constant even when paths include repeated births and deaths.
    for n in (3, 4, 5):
        for steps in (n - 1, n + 3, n + 5):
            u = Fraction(2, 5)
            low_rate, high_rate = Fraction(1), Fraction(2)
            up = Rates(high_rate, low_rate, high_rate, low_rate, u)
            down = Rates(low_rate, high_rate, low_rate, high_rate, u)
            hit_up = enumerate_law(n, steps, up)[0]
            hit_down = enumerate_law(n, steps, down)[0]
            ratio = (high_rate / low_rate)**(n - 1)
            assert hit_up == {tree: ratio * mass for tree, mass in hit_down.items()}

    # The zero-weight unary ancestor remains part of the denominator.
    star = Node(98, (Node(1, ()), Node(1, ())))
    assert score_bounds(star) == (1, 1)
    wrapped = Node(0, (star,))
    assert score_bounds(wrapped) == (Fraction(2, 102), Fraction(2, 102))


def binom_mass(n, p, k):
    return comb(n, k) * p**k * (1 - p)**(n - k)


def verify_sampling():
    for advantage in (Fraction(0), Fraction(1), Fraction(2)):
        u = Fraction(1, 2)
        rates = Rates(Fraction(1), Fraction(0), 1 + advantage, Fraction(0), u)
        hit = enumerate_law(3, 2, rates)[0]
        full = sum(p for tree, p in hit.items() if score_bounds(tree) == (1, 1))
        assert full == u**2 / (2 + advantage)

    # Recalculate power at the published table's effect sizes and cutoffs.
    for sampled, cutoff, advantage in ((3, 7, 2.65030), (2, 1, 16.12136)):
        scale = sampled * (sampled - 1) / 24
        q0, qs = scale / 2, scale / (2 + advantage)
        cdf0 = sum(binom_mass(100, q0, k) for k in range(cutoff))
        rho = (0.05 - cdf0) / binom_mass(100, q0, cutoff)
        assert 0 <= rho <= 1
        power = sum(binom_mass(100, qs, k) for k in range(cutoff))
        power += rho * binom_mass(100, qs, cutoff)
        assert abs(power - 0.8) < 1e-6

    f = 0.01
    q = -f * log(f) / (1 - f)
    assert round(100 * (1 - exp(-2*q) * (1 + 2*q)), 2) == 0.41
    assert round(100 * (1 - 3 * exp(-2)), 2) == 59.40


def verify_rare_moments():
    # Compare each retained sum with explicit family tuples at 80 digits.
    # These direct formulas for q cover both neutral and nonneutral input.
    with localcontext() as ctx:
        ctx.prec = 80
        for a in (Fraction(1), Fraction(1, 2)):
            result = rare_moments(intensity=2, growth_ratio=a, max_count=4, max_size=5)
            for row in result.by_count[2:]:
                moments = [Decimal(0), Decimal(0)]
                mass = Fraction(0)
                for sizes in product(range(1, 6), repeat=row.count):
                    prob = Fraction(1)
                    for k in sizes:
                        if a == 1:
                            prob *= Fraction(1, k * (k + 1))
                        else:
                            prob *= Fraction(4, k * (k + 1) * (k + 2))
                    mass += prob
                    total = sum(sizes)
                    shares = [Decimal(k) / total for k in sizes]
                    entropy = -sum(x * x.ln() for x in shares) / Decimal(row.count).ln()
                    decimal_prob = Decimal(prob.numerator) / prob.denominator
                    moments[0] += decimal_prob * entropy
                    moments[1] += decimal_prob * entropy**2
                assert row.kept_mass == mass
                for bounds, value in zip((row.kept_first, row.kept_second), moments):
                    assert bounds[0] <= Fraction(value) <= bounds[1]


if __name__ == "__main__":
    verify_finite()
    verify_sampling()
    verify_rare_moments()
    print("Verified 18 labelled-history laws, 9 birth/death rate swaps, "
          "unary ancestor scores, 3 selection laws, the sampling examples "
          "and 6 rare-mutation convolution rows against direct sums.")
