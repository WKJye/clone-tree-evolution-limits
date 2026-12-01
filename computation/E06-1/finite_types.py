"""Certified finite-size J¹ law at the first hit of N in a multitype clone model.

Each birth keeps its parent. A mutation creates a new child clone even when
the child's type equals the parent's type. All deaths have strictly positive
rates. The jump cutoff applies to tree enumeration. The eventual probability
of hitting N is calculated independently, without a time or jump cutoff.
"""

import argparse
from collections import Counter, defaultdict, deque
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from pathlib import Path
import sys
from typing import NamedTuple

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "E06"))
from finite_law import Node as UntypedNode, interval_text, probability_text, score_bounds


ZERO = Fraction(0)
ONE = Fraction(1)


@dataclass(frozen=True)
class Model:
    birth: tuple
    death: tuple
    mutation: tuple
    transition: tuple

    def __post_init__(self):
        birth = tuple(map(Fraction, self.birth))
        death = tuple(map(Fraction, self.death))
        mutation = self.mutation
        if isinstance(mutation, (int, str, float, Fraction)):
            mutation = [mutation] * len(birth)
        mutation = tuple(map(Fraction, mutation))
        transition = tuple(tuple(map(Fraction, row)) for row in self.transition)
        n = len(birth)
        if not n or len(death) != n or len(mutation) != n or len(transition) != n:
            raise ValueError("birth, death, mutation and transition must have matching type counts")
        if min(birth) < 0 or min(death) <= 0 or min(mutation) < 0 or max(mutation) > 1:
            raise ValueError("require birth >= 0, death > 0 and mutation in [0, 1]")
        if any(len(row) != n or min(row) < 0 or sum(row) != 1 for row in transition):
            raise ValueError("transition must be a square row-stochastic matrix")
        for name, value in (("birth", birth), ("death", death), ("mutation", mutation),
                            ("transition", transition)):
            object.__setattr__(self, name, value)


class Node(NamedTuple):
    kind: int
    count: int
    children: tuple = ()


def check_start(cells, model, founder):
    if cells < 1 or not 0 <= founder < len(model.birth):
        raise ValueError("require a positive target and a valid founder type (zero-based)")


def type_count_jumps(state, model):
    """Unnormalised rates for each new type-count vector."""
    newborn = [ZERO] * len(state)
    for i, count in enumerate(state):
        if not count:
            continue
        births = count * model.birth[i]
        marked = births * model.mutation[i]
        newborn[i] += births - marked
        for j, p in enumerate(model.transition[i]):
            newborn[j] += marked * p
        target = list(state)
        target[i] -= 1
        yield tuple(target), count * model.death[i]
    for j, rate in enumerate(newborn):
        if rate:
            target = list(state)
            target[j] += 1
            yield tuple(target), rate


def hit_probability(cells, model, founder=0):
    """Exact harmonic measure h(founder) from the finite type-count chain."""
    check_start(cells, model, founder)
    if cells == 1:
        return ONE
    if model.birth[founder] == 0:
        return ZERO
    # Identical death/birth ratios already give a one-dimensional jump chain.
    ratio = model.death[founder] / model.birth[founder]
    if not model.mutation[founder] or all(d == ratio*b for b, d in zip(model.birth, model.death)):
        if ratio == 1:
            return Fraction(1, cells)
        return (1 - ratio) / (1 - ratio**cells)

    start = tuple(int(i == founder) for i in range(len(model.birth)))
    queue = deque([start])
    index = {start: 0}
    rows, rhs = [], []
    while queue:
        state = queue.popleft()
        position = index[state]
        row = defaultdict(Fraction)
        boundary = ZERO
        for target, rate in type_count_jumps(state, model):
            row[position] += rate
            size = sum(target)
            if size == cells:
                boundary += rate
            elif size:
                if target not in index:
                    index[target] = len(index)
                    queue.append(target)
                row[index[target]] -= rate
        rows.append(dict(row))
        rhs.append(boundary)

    # The transient killed generator is a nonsingular M-matrix. All its
    # principal minors are positive, so the pivots in this order are nonzero.
    for i, pivot_row in enumerate(rows):
        pivot = pivot_row[i]
        for j in range(i + 1, len(rows)):
            entry = rows[j].pop(i, ZERO)
            if not entry:
                continue
            factor = entry / pivot
            for k, value in pivot_row.items():
                if k > i:
                    rows[j][k] = rows[j].get(k, ZERO) - factor * value
            rhs[j] -= factor * rhs[i]
    for i in reversed(range(len(rows))):
        remainder = sum(value * rhs[k] for k, value in rows[i].items() if k > i)
        rhs[i] = (rhs[i] - remainder) / rows[i][i]
    return rhs[0]


def tree_jump_function(model):
    @lru_cache(maxsize=4096)
    def jumps(node):
        kind, count, children = node
        rates = defaultdict(Fraction)
        births = count * model.birth[kind]
        marked = births * model.mutation[kind]
        if births > marked:
            rates[Node(kind, count + 1, children), 1] += births - marked
        if marked:
            for child_kind, weight in enumerate(model.transition[kind]):
                if weight:
                    child = Node(child_kind, 1)
                    family = tuple(sorted((*children, child)))
                    rates[Node(kind, count, family), 1] += marked * weight
        if count:
            new = Node(kind, count - 1, children) if count > 1 or children else None
            rates[new, -1] += count * model.death[kind]
        for child, multiplicity in Counter(children).items():
            others = list(children)
            others.remove(child)
            for (replacement, delta), rate in jumps(child):
                family = others if replacement is None else [*others, replacement]
                new = Node(kind, count, tuple(sorted(family))) if count or family else None
                rates[new, delta] += multiplicity * rate
        return tuple(rates.items())
    return jumps


@dataclass
class Law:
    hit: dict
    extinct: Fraction
    unresolved: Fraction
    hit_probability: Fraction

    @property
    def omitted_success(self):
        return self.hit_probability - sum(self.hit.values(), ZERO)


def enumerate_law(cells, steps, model, founder=0):
    """Subprobability mass on terminal typed weighted trees within steps."""
    check_start(cells, model, founder)
    if steps < 0:
        raise ValueError("steps must be nonnegative")
    root = Node(founder, 1)
    if cells == 1:
        return Law({root: ONE}, ZERO, ZERO, ONE)
    jumps = tree_jump_function(model)
    active = {(1, root): ONE}
    hit = defaultdict(Fraction)
    extinct = ZERO
    for _ in range(steps):
        following = defaultdict(Fraction)
        for (size, tree), mass in active.items():
            choices = jumps(tree)
            factor = mass / sum(rate for _, rate in choices)
            for (new, delta), rate in choices:
                prob = factor * rate
                if new is None:
                    extinct += prob
                elif size + delta == cells:
                    hit[new] += prob
                else:
                    following[size + delta, new] += prob
        active = following
        if not active:
            break
    unresolved = sum(active.values(), ZERO)
    result = Law(dict(hit), extinct, unresolved, hit_probability(cells, model, founder))
    assert sum(hit.values(), ZERO) + extinct + unresolved == ONE
    assert ZERO <= result.omitted_success <= unresolved
    return result


@lru_cache(maxsize=4096)
def untyped(tree):
    return UntypedNode(tree.count, tuple(sorted(untyped(child) for child in tree.children)))


@dataclass(frozen=True)
class Summary:
    mean: tuple
    second_moment: tuple
    variance: tuple
    cdf: tuple | None


def summarize(law, cdf_at=None):
    h = law.hit_probability
    if not h:
        raise ValueError("cannot condition on a zero-probability hit")
    if cdf_at is not None:
        cdf_at = Fraction(cdf_at)
        if not 0 <= cdf_at <= 1:
            raise ValueError("CDF threshold must belong to [0, 1]")
    missing = law.omitted_success
    first_lo = first_hi = second_lo = second_hi = cdf_lo = cdf_hi = ZERO
    for tree, mass in law.hit.items():
        lo, hi = score_bounds(untyped(tree))
        first_lo += mass * lo
        first_hi += mass * hi
        second_lo += mass * lo**2
        second_hi += mass * hi**2
        if cdf_at is not None:
            cdf_lo += mass * (hi <= cdf_at)
            cdf_hi += mass * (lo <= cdf_at)
    mean = first_lo / h, (first_hi + missing) / h
    second = second_lo / h, (second_hi + missing) / h
    variance = max(ZERO, second[0] - mean[1]**2), min(Fraction(1, 4), second[1] - mean[0]**2)
    cdf = None
    if cdf_at is not None:
        cdf = (ONE if cdf_at == 1 else cdf_lo/h, (cdf_hi + missing)/h)
    return Summary(mean, second, variance, cdf)


def vector(value):
    return tuple(Fraction(item) for item in value.split(","))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cells", type=int, default=3)
    parser.add_argument("--steps", type=int, default=7)
    parser.add_argument("--founder", type=int, default=0)
    parser.add_argument("--birth", default="1,2")
    parser.add_argument("--death", default="1/5,1/3")
    parser.add_argument("--mutation", default="1/3", help="one probability or a comma-separated vector")
    parser.add_argument("--transition", default="1/2,1/2;1/3,2/3",
                        help="row-stochastic, with commas between columns and semicolons between rows")
    parser.add_argument("--cdf", type=Fraction, default=Fraction(1, 2))
    args = parser.parse_args()
    try:
        mutation = vector(args.mutation) if "," in args.mutation else Fraction(args.mutation)
        model = Model(vector(args.birth), vector(args.death), mutation,
                      tuple(vector(row) for row in args.transition.split(";")))
        law = enumerate_law(args.cells, args.steps, model, args.founder)
    except (ValueError, ZeroDivisionError) as exc:
        parser.error(str(exc))
    print(f"N={args.cells} steps={args.steps} terminal_states={len(law.hit)}")
    print(f"eventual_hit={probability_text(law.hit_probability)}")
    print(f"extinct_by_cutoff={probability_text(law.extinct)}")
    print(f"unresolved={probability_text(law.unresolved)}")
    print(f"omitted_success={probability_text(law.omitted_success)}")
    if law.hit_probability:
        try:
            result = summarize(law, args.cdf)
        except ValueError as exc:
            parser.error(str(exc))
        tail = law.omitted_success / law.hit_probability
        print(f"conditional_tail={interval_text(tail, tail)}")
        print(f"conditional_cdf({args.cdf})={interval_text(*result.cdf)}")
        for name in ("mean", "second_moment", "variance"):
            print(f"conditional_{name}={interval_text(*getattr(result, name))}")
    else:
        print("Conditional distribution undefined because the target cannot be reached.")


if __name__ == "__main__":
    main()
