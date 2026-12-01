"""Enumerate a birth–death–mutation clone tree up to first hitting N cells.

Example: python3 finite_law.py --cells 4 --mutation 1/3 --death 1/4 --steps 8 --states
Rates accept integer ratios or finite decimals. At a birth the parent remains;
the newborn either joins the same clone or starts a new child clone.
"""

import argparse
from collections import Counter, defaultdict
from dataclasses import dataclass
from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR, localcontext
from fractions import Fraction
from functools import lru_cache
from typing import NamedTuple


class Node(NamedTuple):
    count: int
    children: tuple


FOUNDER = Node(1, ())
ZERO = Fraction(0)
ONE = Fraction(1)


@dataclass(frozen=True)
class Rates:
    birth: Fraction
    death: Fraction
    mutant_birth: Fraction
    mutant_death: Fraction
    mutation: Fraction


def neutral_pure_birth_zero_atom(cells, mutation):
    """Exact P(J¹=0) in O(cells) rational steps, including singleton trees.

    In the random recursive cell tree, the marks must all lie on one chain.
    For the newest cell j, its earlier nonroot ancestors have independent
    indicators of means 1/i (2 <= i < j). Thus chain_to_newest is the
    probability that every previous mark is ancestral to j.
    """
    mutation = Fraction(mutation)
    if cells < 1 or not 0 <= mutation <= 1:
        raise ValueError("cells must be positive and mutation in [0, 1]")
    if not mutation:
        return ONE
    unmarked = 1 - mutation
    zero_atom = chain_to_newest = ONE
    for j in range(2, cells + 1):
        zero_atom = unmarked * zero_atom + mutation * chain_to_newest
        chain_to_newest *= unmarked + mutation / j
    return zero_atom


def events(node, rates, is_root):
    """Yield (replacement subtree, change in cell count, unnormalised rate)."""
    birth = rates.birth if is_root else rates.mutant_birth
    death = rates.death if is_root else rates.mutant_death
    count, children = node
    if count * birth:
        if rates.mutation < 1:
            yield Node(count + 1, children), 1, count * birth * (1 - rates.mutation)
        if rates.mutation > 0:
            family = tuple(sorted((*children, FOUNDER)))
            yield Node(count, family), 1, count * birth * rates.mutation
    if count * death:
        replacement = Node(count - 1, children) if count > 1 or children else None
        yield replacement, -1, count * death

    for child, multiplicity in Counter(children).items():
        siblings = list(children)
        siblings.remove(child)
        for updated, delta, rate in events(child, rates, False):
            family = siblings if updated is None else [*siblings, updated]
            # Only empty subtrees disappear. An extinct ancestor with any
            # living descendants stays even if it has just one child.
            replacement = Node(count, tuple(sorted(family))) if count or family else None
            yield replacement, delta, multiplicity * rate


def enumerate_law(cells, steps, rates):
    hit = defaultdict(Fraction)
    active = {(1, FOUNDER): ONE}
    extinct = stalled = ZERO
    if cells == 1:
        return {FOUNDER: ONE}, ZERO, ZERO, ZERO
    for _ in range(steps):
        following = defaultdict(Fraction)
        for (size, tree), mass in active.items():
            moves = list(events(tree, rates, True))
            total = sum(rate for _, _, rate in moves)
            if total == 0:
                stalled += mass
                continue
            for new_tree, delta, rate in moves:
                share = mass * rate / total
                if new_tree is None:
                    extinct += share
                elif size + delta == cells:
                    hit[new_tree] += share
                else:
                    following[size + delta, new_tree] += share
        active = following
        if not active:
            break
    unresolved = sum(active.values(), ZERO)
    assert sum(hit.values(), ZERO) + extinct + stalled + unresolved == ONE
    return hit, extinct, stalled, unresolved


@lru_cache(maxsize=None)
def log_bounds(integer):
    """Rational outward enclosure from correctly rounded Decimal.ln."""
    if integer == 1:
        return ZERO, ZERO
    with localcontext() as ctx:
        ctx.prec = 32
        value = Decimal(integer).ln()
        return Fraction(value.next_minus()), Fraction(value.next_plus())


@lru_cache(maxsize=None)
def score_parts(tree):
    """Return subtree mass, denominator and two bounds on the numerator."""
    size, children = tree
    parts = [score_parts(child) for child in children]
    masses = [part[0] for part in parts]
    descendants = sum(masses)
    denominator = descendants + sum(part[1] for part in parts)
    low = sum((part[2] for part in parts), ZERO)
    high = sum((part[3] for part in parts), ZERO)
    if len(masses) > 1:
        if min(masses) == max(masses):
            low += descendants
            high += descendants
        else:
            # descendants * H = sum s_j (ln descendants - ln s_j) / ln degree
            log_total_low, log_total_high = log_bounds(descendants)
            log_degree_low, log_degree_high = log_bounds(len(masses))
            low += sum(s * (log_total_low - log_bounds(s)[1]) for s in masses) / log_degree_high
            high += sum(s * (log_total_high - log_bounds(s)[0]) for s in masses) / log_degree_low
    return size + descendants, denominator, low, high


def score_bounds(tree):
    _, denominator, low, high = score_parts(tree)
    if not denominator:
        return ZERO, ZERO
    return max(ZERO, low / denominator), min(ONE, high / denominator)


def eventual_hit(cells, rates):
    """Exact probability if neutral, or zero when founder cannot give birth."""
    if cells == 1:
        return ONE
    if not rates.birth:
        return ZERO
    if (rates.birth, rates.death) != (rates.mutant_birth, rates.mutant_death):
        return None
    ratio = rates.death / rates.birth
    if ratio == 1:
        return Fraction(1, cells)
    return (1 - ratio) / (1 - ratio ** cells)


def interval_text(low, high, digits=12):
    """Print endpoints rounded outward, including the last display digit."""
    scale = 10 ** digits
    left = low * scale
    right = high * scale
    endpoints = [left.numerator // left.denominator, -(-right.numerator // right.denominator)]
    return "[" + ", ".join(f"{v // scale}.{v % scale:0{digits}d}" for v in endpoints) + "]"


def probability_text(value):
    """Keep large exact rational outputs readable and avoid int-to-string limits."""
    if max(value.numerator.bit_length(), value.denominator.bit_length()) <= 640:
        return str(value)
    with localcontext() as ctx:
        ctx.prec = 15
        numerator, denominator = Decimal(value.numerator), Decimal(value.denominator)
        ctx.rounding = ROUND_FLOOR
        low = numerator / denominator
        ctx.rounding = ROUND_CEILING
        high = numerator / denominator
        return f"[{low:E}, {high:E}]"


def display_tree(tree):
    children = ",".join(display_tree(child) for child in tree.children)
    return f"{tree.count}({children})" if children else str(tree.count)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cells", type=int, default=4, help="target living cell count")
    parser.add_argument("--steps", type=int, help="max birth/death events; default cells-1")
    parser.add_argument("--birth", type=Fraction, default=ONE, help="founder clone birth rate")
    parser.add_argument("--death", type=Fraction, default=ZERO, help="founder clone death rate")
    parser.add_argument("--mutant-birth", type=Fraction, help="all nonfounder clones; default --birth")
    parser.add_argument("--mutant-death", type=Fraction, help="all nonfounder clones; default --death")
    parser.add_argument("--mutation", type=Fraction, default=Fraction(1, 2), help="probability per birth")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--states", action="store_true", help="list each terminal tree and its mass")
    mode.add_argument("--zero-only", action="store_true", help="exact zero atom at N, neutral pure birth only")
    mode.add_argument("--cdf", type=Fraction, metavar="X", help="bound P(J1 <= X | hit N) for 0 <= X <= 1")
    args = parser.parse_args()
    steps = args.cells - 1 if args.steps is None else args.steps
    mb = args.birth if args.mutant_birth is None else args.mutant_birth
    md = args.death if args.mutant_death is None else args.mutant_death
    if args.cells < 1 or steps < 0:
        parser.error("cells must be positive and steps nonnegative")
    if min(args.birth, args.death, mb, md) < 0 or not 0 <= args.mutation <= 1:
        parser.error("rates must be nonnegative and mutation in [0, 1]")
    if args.cdf is not None and not 0 <= args.cdf <= 1:
        parser.error("--cdf must be in [0, 1]")
    if args.zero_only:
        if args.death or md or args.birth != mb:
            parser.error("--zero-only requires neutral pure birth")
        if args.cells > 1 and not args.birth:
            parser.error("--zero-only requires a positive birth rate to reach this target")
        zero_atom = neutral_pure_birth_zero_atom(args.cells, args.mutation)
        print(f"cells={args.cells} J1_zero_probability={probability_text(zero_atom)} (singletons score 0)")
        if args.steps is not None:
            by_cutoff = zero_atom if steps >= args.cells - 1 else ZERO
            print(f"hit_and_J1_zero_by_cutoff={probability_text(by_cutoff)}")
        return
    rates = Rates(args.birth, args.death, mb, md, args.mutation)
    hit, extinct, stalled, unresolved = enumerate_law(args.cells, steps, rates)
    found = sum(hit.values(), ZERO)
    known_hit = eventual_hit(args.cells, rates)
    omitted = unresolved if known_hit is None else known_hit - found
    assert 0 <= omitted <= unresolved
    print(f"cells={args.cells} steps={steps} hit_states={len(hit)}")
    print(f"hit_by_cutoff={found} extinct_by_cutoff={extinct} stalled_identified={stalled} unresolved={unresolved}")
    print(f"eventual_hit_probability={known_hit}" if known_hit is not None
          else f"eventual_hit_probability_in=[{found}, {found + omitted}]")
    print(f"omitted_hit_mass_upper={omitted}")
    print("J1 convention: zero denominator scores 0; extinct ancestral vertices retained.")
    moments = [[ZERO, ZERO], [ZERO, ZERO]]
    zero_mass = ZERO
    cdf_low = cdf_high = ZERO
    for tree, mass in hit.items():
        lo, hi = score_bounds(tree)
        if hi == 0:
            zero_mass += mass
        if args.cdf is not None:
            if hi <= args.cdf:
                cdf_low += mass
            if lo <= args.cdf:
                cdf_high += mass
        for power, pair in enumerate(moments, 1):
            pair[0] += mass * lo ** power
            pair[1] += mass * hi ** power
        if args.states:
            print(f"tree={display_tree(tree)} hit_mass={mass} J1={interval_text(lo, hi)}")
    print(f"hit_and_J1_zero_by_cutoff={zero_mass}")
    denominator = found + omitted
    if not denominator:
        print("Moments conditional on hitting the target are undefined (probability zero).")
        return
    print("Bounds conditional on eventually hitting the target, including any omitted hits:")
    if args.cdf is not None:
        lower = ONE if args.cdf == ONE else cdf_low / denominator
        upper = (cdf_high + omitted) / denominator
        print(f"cdf_at_{args.cdf}={interval_text(lower, upper)}")
    for name, (low, high) in zip(("mean", "second_moment"), moments):
        print(f"{name}={interval_text(low / denominator, (high + omitted) / denominator)}")
    mean, second = moments
    var_low = second[0] / denominator - ((mean[1] + omitted) / denominator) ** 2
    var_high = (second[1] + omitted) / denominator - (mean[0] / denominator) ** 2
    print(f"variance={interval_text(max(ZERO, var_low), min(Fraction(1, 4), var_high))}")


if __name__ == "__main__":
    main()
