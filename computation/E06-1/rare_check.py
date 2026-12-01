"""Finite-size rare-mutation check for b=(2,epsilon,epsilon), d=(1,1,2).

Founder births mutate with probability 1/N, equally into types 1 and 2.
In the positive-birth comparison model every nonfounder birth has the same
mutation probability. Its transition row may be arbitrary. The uniform
coupling bound includes all of its possible descendants.
"""

import argparse
from dataclasses import dataclass
from decimal import Decimal, localcontext
from fractions import Fraction

from finite_types import interval_text


Q = Fraction
SCALE = 1 << 88
HIT_ZERO, HIT_ONE, FAIL, LOST = -1, -2, -3, -4


@dataclass(frozen=True)
class Bounds:
    hit: tuple
    mean: tuple
    second_moment: tuple
    variance: tuple


def bernoulli_variance(p):
    return p * (1-p)


def bernoulli_bounds(hit, probability):
    lo, hi = probability
    vl, vh = bernoulli_variance(lo), bernoulli_variance(hi)
    vmax = Q(1, 4) if lo <= Q(1, 2) <= hi else max(vl, vh)
    return Bounds(hit, probability, probability, (min(vl, vh), vmax))


def perturbation_bounds(baseline, conditional_tv, hit_change):
    lo = max(0, baseline.mean[0] - conditional_tv)
    hi = min(1, baseline.mean[1] + conditional_tv)
    # The two raw moments coincide in the baseline Bernoulli model.
    # The positive-birth tree can have intermediate scores.
    variance = max(0, lo - hi**2), min(Q(1, 4), hi - lo**2)
    hit = max(0, baseline.hit[0] - hit_change), min(1, baseline.hit[1] + hit_change)
    return Bounds(hit, (lo, hi), (lo, hi), variance)


def projected_law(target, budget, steps):
    """Outward enclosure for terminal outcomes of the sterile-mutant model."""
    if target < 3 or budget < 0 or steps < 0:
        raise ValueError("require N >= 3 and nonnegative budget and steps")
    # n includes the founder type (n-i-j cells) and the two mutant types.
    # Every positive-weight state has at least one founder. If the founder
    # vanishes before hitting N, the remaining sterile cells can only die.
    states = []
    for n in range(1, target):
        for i in range(min(n-1, budget)+1):
            for j in range(min(n-1-i, budget-i)+1):
                states.append((n, i, j))
    index = {key: idx for idx, key in enumerate(states)}

    def successor(n, i, j):
        if n == target:
            return HIT_ONE if i+j >= 2 else HIT_ZERO
        if n == i+j:
            return FAIL
        if i+j > budget:
            return LOST
        return index[n, i, j]

    transitions = []
    for n, i, j in states:
        a = n-i-j
        # All continuous-time rates are multiplied by N before normalisation.
        choices = [(successor(n+1, i, j), 2*a*(target-1)),
                   (successor(n+1, i+1, j), a),
                   (successor(n+1, i, j+1), a),
                   (successor(n-1, i, j), target*a)]
        if i:
            choices.append((successor(n-1, i-1, j), target*i))
        if j:
            choices.append((successor(n-1, i, j-1), 2*target*j))
        denominator = target*(3*a+i+2*j)
        assert sum(rate for _, rate in choices) == denominator
        transitions.append((denominator, choices))

    active = [0] * len(states)
    active[index[1, 0, 0]] = SCALE
    outcomes = {HIT_ONE: 0, HIT_ZERO: 0, FAIL: 0}
    for _ in range(steps):
        later = [0] * len(states)
        for idx, mass in enumerate(active):
            if not mass:
                continue
            denominator, choices = transitions[idx]
            for dest, numerator in choices:
                share = mass * numerator // denominator
                if dest >= 0:
                    later[dest] += share
                elif dest != LOST:
                    outcomes[dest] += share
        active = later
    pos, neg, fail = (outcomes[key] for key in (HIT_ONE, HIT_ZERO, FAIL))
    missing = SCALE - pos - neg - fail
    assert 0 <= sum(active) <= missing
    hit = Q(pos+neg, SCALE), Q(SCALE-fail, SCALE)
    # Extreme assignments of the unclassified mass to a successful zero or
    # one give the sharp ratio bounds based on these three lower masses.
    probability = Q(pos, SCALE-fail), Q(pos+missing, SCALE-fail)
    return bernoulli_bounds(hit, probability), Q(missing, SCALE)


def positive_birth_check(target, budget, steps, epsilon):
    baseline, missing = projected_law(target, budget, steps)
    if not baseline.hit[0]:
        raise ValueError("increase steps until successful paths have positive accumulated mass")
    eps = Q(epsilon)
    if eps < 0:
        raise ValueError("epsilon cannot be negative")
    # The founder's clonal rates are alpha=2*(1-1/N), delta=1. Before
    # founder loss or a founder-only size N, E integral(A dt) <= (N-1)/(alpha-1).
    # Mutations arrive at rate (2/N)*A. Their complete sterile lifetimes
    # have mean 3/4. The first extra birth probability is at most epsilon
    # times this unconditional expected aggregate mutant cell-time.
    discrepancy = Q(3*(target-1), 2*(target-2)) * eps
    # Among successful paths, the unnormalised mass shared by the two
    # laws is at least max(h0,h1)-discrepancy. Normalising leaves TV at
    # most discrepancy/max(h0,h1), hence at most discrepancy/h0.
    conditional_tv = min(1, discrepancy / baseline.hit[0])
    return baseline, perturbation_bounds(baseline, conditional_tv, discrepancy), missing


def limit_check(epsilon):
    # r0=1 and the limiting immigration rate integrated to the hitting
    # time is 2. Mutant ages are independent Exp(1) after random labelling.
    # The surviving sterile sons have Poisson mean 2*(1/2)*(1/2 + 1/3).
    with localcontext() as ctx:
        ctx.prec = 55
        x = -Decimal(5) / Decimal(6)
        low = Q(x.next_minus().exp().next_minus())
        high = Q(x.next_plus().exp().next_plus())
    lo, hi = 1 - Q(11, 6)*high, 1 - Q(11, 6)*low
    baseline = bernoulli_bounds((Q(1,2), Q(1,2)), (lo, hi))
    # At a random Exp(1) age the expected cell-time of a sterile family
    # is 1/(1+d). Sum over Poisson(2) families and multiply by epsilon.
    tv = Q(5, 6) * Q(epsilon)
    return baseline, perturbation_bounds(baseline, tv, Q(0))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sizes", type=int, nargs="+", default=[8, 16, 32, 64])
    parser.add_argument("--budget", type=int, default=10, help="maximum retained live mutant count")
    parser.add_argument("--steps", type=int, help="event cutoff (default max(120,6*N))")
    parser.add_argument("--epsilon", type=Q, default=Q(1, 10_000), help="positive mutant birth rate")
    args = parser.parse_args()
    for n in args.sizes:
        steps = max(120, 6*n) if args.steps is None else args.steps
        base, positive, missing = positive_birth_check(n, args.budget, steps, args.epsilon)
        print(f"N={n} steps={steps} cap={args.budget} missing={interval_text(missing, missing, 9)}")
        for label, row in (("sterile", base), ("positive", positive)):
            print(f"  {label}: hit={interval_text(*row.hit, 7)} mean={interval_text(*row.mean, 7)}"
                  f" var={interval_text(*row.variance, 7)}")
    for label, row in zip(("sterile", "positive"), limit_check(args.epsilon)):
        print(f"limit {label}: mean={interval_text(*row.mean, 9)} var={interval_text(*row.variance, 9)}")


if __name__ == "__main__":
    main()
