"""First-hit approximants of the constant in the fixed-mutation theorem.

The state retains the founder clone and the type counts in each of its
direct daughter families. Inputs and transition probabilities are rational.
"""

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "E06"))
from finite_law import Node, interval_text, score_bounds


@lru_cache(maxsize=None)
def local_score(sizes):
    # On a star, the full-tree formula equals the local score of the founder.
    return score_bounds(Node(0, tuple(Node(size, ()) for size in sizes)))


def changed(row, index, delta):
    return row[:index] + (row[index] + delta,) + row[index + 1:]


def root_approximation(model, founder, target, steps, growth, h):
    """Bound E of the root entropy under the discounted first-hit law.

    Provide the positive Perron eigenpair (growth, h) for the given model.
    The bounds account for unvisited paths at this target size. Target size
    must also increase to recover the infinite-population constant.
    """
    growth = F(growth)
    h = tuple(map(F, h))
    types = range(len(model.birth))
    if len(h) != len(types) or min(h) <= 0 or growth <= 0:
        raise ValueError("require a positive Perron eigenpair")
    if target < 1 or steps < 0 or founder not in types:
        raise ValueError("invalid target, event limit or founder type")
    clonal = tuple(b * (1-u) for b, u in zip(model.birth, model.mutation))
    mutant = tuple(tuple(model.birth[i]*model.mutation[i]*p for p in model.transition[i])
                   for i in types)
    for i in types:
        generated = (clonal[i] - model.death[i]) * h[i]
        generated += sum(mutant[i][j] * h[j] for j in types)
        if generated != growth * h[i]:
            raise ValueError("provided eigenpair does not solve A h = growth h")
    single = [tuple(int(k == j) for k in types) for j in types]
    if target == 1:
        return F(0), F(0), F(0)

    @lru_cache(maxsize=None)
    def moves(root, families):
        counts = tuple(root * single[founder][i] + sum(row[i] for row in families)
                       for i in types)
        weight = sum(c * w for c, w in zip(counts, h))
        total_rate = sum(counts[i] * (model.birth[i] + model.death[i]) for i in types)
        rates = defaultdict(F)

        def add(new_root, new_families, intensity, kind, delta):
            after = weight + delta * h[kind]
            if intensity and after:
                key = new_root, tuple(sorted(new_families))
                rates[key] += intensity * after / ((total_rate + growth) * weight)

        if root:
            add(root + 1, families, root * clonal[founder], founder, 1)
            add(root - 1, families, root * model.death[founder], founder, -1)
            for j in types:
                add(root, (*families, single[j]), root * mutant[founder][j], j, 1)
        for row, times in Counter(families).items():
            others = list(families)
            others.remove(row)
            for i, count in enumerate(row):
                if not count:
                    continue
                smaller = changed(row, i, -1)
                add(root, [*others, smaller] if any(smaller) else others,
                    times * count * model.death[i], i, -1)
                for j in types:
                    rate = mutant[i][j] + (clonal[i] if i == j else 0)
                    add(root, [*others, changed(row, j, 1)], times * count * rate, j, 1)
        assert sum(rates.values()) == 1
        return tuple((state, prob, state[0] + sum(map(sum, state[1])) == target)
                     for state, prob in rates.items())

    active = {(1, ()): F(1)}
    lower = upper = F(0)
    for _ in range(steps):
        following = defaultdict(F)
        for (root, families), mass in active.items():
            for state, prob, done in moves(root, families):
                contribution = mass * prob
                if done:
                    lo, hi = local_score(tuple(sorted(map(sum, state[1]))))
                    lower += contribution * lo
                    upper += contribution * hi
                else:
                    following[state] += contribution
        active = following
        if not active:
            break
    unresolved = sum(active.values(), F(0))
    moves.cache_clear()
    return lower, upper + unresolved, unresolved


def example_model():
    from finite_types import Model
    return Model((1, 2), (F(1, 2), F(1, 2)), F(1),
                 ((F(1, 2), F(1, 2)), (F(1, 2), F(1, 2))))


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cells", type=int, default=4)
    parser.add_argument("--steps", type=int, default=14)
    args = parser.parse_args()
    model = example_model()
    # The weights pi B_i h_i, normalized, are (1/3, 2/3).
    bounds = [root_approximation(model, i, args.cells, args.steps, 1, (1, 2))
              for i in (0, 1)]
    average = [(bounds[0][i] + 2*bounds[1][i]) / 3 for i in (0, 1, 2)]
    print(f"target={args.cells} steps={args.steps} "
          f"root_constant_approximant={interval_text(*average[:2])} "
          f"event_tail<={interval_text(average[2], average[2])}")
