"""Cross-check the E06-6 identities with the E06 and E07-1 implementations."""

from fractions import Fraction
from itertools import combinations
from math import exp, fsum, isclose, log
from pathlib import Path
from random import Random
import runpy
import sys


ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "E06"))
from finite_law import Rates, enumerate_law

sections = runpy.run_path(str(ROOT / "E07-1" / "verify.py"))


def entropy(sizes):
    total = sum(sizes)
    return -fsum((x / total) * log(x / total) for x in sizes if x)


def unit_scores(parent, mass):
    subtree = list(mass)
    children = [[] for _ in mass]
    for i in reversed(range(1, len(mass))):
        subtree[parent[i]] += subtree[i]
        children[parent[i]].append(i)
    total, old, conservative, shannon, unary = 0, 0.0, 0.0, 0.0, 0
    for i, kids in enumerate(children):
        sizes = [subtree[j] for j in kids if subtree[j]]
        d = sum(sizes)
        total += d
        if len(sizes) == 1:
            unary += d
        elif len(sizes) > 1:
            weighted = d * entropy(sizes)
            shannon += weighted
            old += weighted / log(len(sizes))
            conservative += weighted * d / (subtree[i] * log(len(sizes)))
    phi = lambda x: x * log(x) if x else 0.0
    telescoped = phi(subtree[0]) - fsum(phi(s) - phi(s-x) for s, x in zip(subtree, mass))
    assert isclose(telescoped, shannon, abs_tol=2e-12, rel_tol=2e-12)
    if not total:
        return 0, 0, 1, 0
    return old / total, conservative / total, (old + unary) / total, exp(shannon / total)


def flatten(tree):
    parent, mass = [], []
    def visit(node, father):
        idx = len(mass)
        parent.append(father)
        mass.append(node.count)
        for child in node.children:
            visit(child, idx)
    visit(tree, -1)
    return parent, mass


def main():
    rng = Random(46)
    for _ in range(600):
        size = rng.randrange(1, 30)
        parent = [-1] + [rng.randrange(i) for i in range(1, size)]
        mass = [rng.randrange(7) for _ in range(size)]
        mass[0] += 1
        old, conservative, new, effective = unit_scores(parent, mass)
        by_sections = sections["score"](parent, [0] + [1] * (size - 1), mass)
        assert isclose(new, by_sections, abs_tol=1e-12)
        assert -1e-12 <= conservative <= old + 1e-12 <= new + 2e-12 and effective >= 0

    for longer in (1, 2, 3, 20):
        for masses in ([0, 2, 5], [8, 5, 2], [9, 1, 1]):
            q = masses[2] / sum(masses[1:])
            c = 1 + q * (longer - 1)
            base = entropy(masses[1:])
            new = sections["score"]([-1,0,0], [0,1,longer], masses)
            effective = exp(sections["longitudinal"]([-1,0,0], [0,1,longer], masses))
            assert isclose(new, (base / log(2) + q * (longer - 1)) / c)
            assert isclose(effective, exp(base / c))

    for u in map(Fraction, ("1/4","1/2","1")):
        for a in map(Fraction, ("1/2","1","2","4")):
            rates = Rates(Fraction(1), Fraction(0), a, Fraction(0), u)
            hit, extinct, stalled, unresolved = enumerate_law(3, 2, rates)
            assert not (extinct or stalled or unresolved)
            fork = Fraction(0)
            for tree, probability in hit.items():
                old, conservative, new, effective = unit_scores(*flatten(tree))
                assert new == 1
                if old > 0:
                    assert old == 1 and isclose(conservative, 2/3) and effective == 2
                    fork += probability
                else:
                    assert conservative == 0 and effective in (0, 1)
            assert fork == u*u / (1+a)

    # Uniformize the first exponential wait independently. The monotone
    # quadrature brackets the conditional rejection probability to 1/bins.
    clocks = 0
    bins = 1024
    for r1, r2 in ((2, 5), (3, 7)):
        for alpha in (Fraction(1, 20), Fraction(1, 5)):
            for multiplier in (1, 2, 3):
                cut = alpha*r1 / ((1-alpha)*r2)
                exact = multiplier*alpha / (1-alpha+multiplier*alpha)
                exponent = float(multiplier*r2*cut/r1)
                lower = fsum(1-(i/bins)**exponent for i in range(1, bins+1)) / bins
                assert lower <= exact <= lower + 1/bins
                value = sections["score"]([-1,0,0], [0,1,1+float(cut)], [1,2,1])
                e = entropy([2,1])/log(2)
                assert isclose(value, 1-(1-e)/(1+float(cut)/3))
                clocks += 1

    # For a root-dominated metric star, pairwise balance is bounded by
    # the total nonfounder fraction for every configuration of lengths.
    for _ in range(250):
        count = rng.randrange(1, 8)
        root = rng.randrange(1, 100)
        children = [rng.randrange(1, 15) for _ in range(count)]
        lengths = [10**rng.uniform(-4,4) for _ in range(count)]
        denominator = root * sum(y*l for y,l in zip(children, lengths))
        numerator = 0
        for i, j in combinations(range(count), 2):
            a, b = children[i], children[j]
            pair = a*b*(lengths[i]+lengths[j])
            denominator += pair
            numerator += pair*4*a*b/(a+b)**2
        assert numerator / denominator <= sum(children)/(root + sum(children)) + 1e-12
    print("600 equal-edge weighted trees, 12 length/weight combinations, "
          f"12 exact selective birth laws, {clocks} clock power integrals "
          "and 250 pairwise star bounds passed.")


if __name__ == "__main__":
    main()
