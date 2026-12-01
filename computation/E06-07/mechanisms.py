"""Exact finite Moran laws on a small rooted clone tree, using the standard library."""
import argparse
import sys
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product
from math import comb, gcd, lcm, log2
from pathlib import Path
from typing import NamedTuple

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "E07-2"))
from verify_balance import Tree, anchored_distance, evenness

# Node order: r, a, b, c, d. The two new daughters of a each arise at most once.
TREE = Tree({0: None, 1: 0, 2: 0, 3: 1, 4: 1}, {1: 1, 2: 1, 3: 1, 4: 1})
INITIAL = (2, 3, 3, 0, 0)
MODELS = ("neutral", "sweep", "coexist", "replace", "radiate")
SWITCH = 8
TIMES = (0, 4, 8, 16, 32)
PAIRS = tuple(combinations(range(5), 2))
ANCHORS = {(x, y): tuple(anchored_distance(TREE, x, y, z) for z in range(5))
           for x, y in PAIRS}


def fitness(model, counts, strength):
    n = sum(counts)
    group = counts[1] + counts[3] + counts[4]
    if model == "neutral":
        return (1,) * 5
    if model == "sweep":
        return (1, 1 + strength, 1, 1 + strength, 1 + strength)
    if model == "late":
        return (1, 1, 1 + strength, 1, 1)
    if model == "coexist":
        sizes = (n - group, group, n - group, group, group)
    elif model == "radiate":
        sizes = (sum(counts[:3]),) * 3 + counts[3:]
    else:
        raise ValueError(model)
    return tuple(n + strength * (n - size) for size in sizes)


@cache
def transition(model, state, strength):
    counts, seen = state
    parents = tuple(x * f for x, f in zip(counts, fitness(model, counts, strength)))
    # Multiples of 1/6 encode 1/3 innovation and a uniform choice of unseen daughters.
    unused = [k for k in (3, 4) if not seen & (1 << (k - 3))]
    births = Counter()
    for k, weight in enumerate(parents):
        if not weight:
            continue
        if k == 1 and unused:
            births[k, seen] += 4 * weight
            for child in unused:
                births[child, seen | (1 << (child - 3))] += 2 * weight // len(unused)
        else:
            births[k, seen] += 6 * weight
    row = Counter()
    for (child, new_seen), birth_weight in births.items():
        for victim, count in enumerate(counts):
            if count:
                new_counts = list(counts)
                new_counts[child] += 1
                new_counts[victim] -= 1
                row[tuple(new_counts), new_seen] += birth_weight * count
    denominator = 6 * sum(parents) * sum(counts)
    assert sum(row.values()) == denominator
    common = gcd(denominator, *row.values())
    return denominator // common, {s: w // common for s, w in row.items()}


def kernel(states, model, strength):
    rows = {s: transition(model, s, strength) for s in states}
    denominator = lcm(*(d for d, _ in rows.values()))
    rows = {s: tuple((target, w * (denominator // d)) for target, w in row.items())
            for s, (d, row) in rows.items()}
    return denominator, rows


def advance(law, denominator, rows):
    result = Counter()
    for s, mass in law.items():
        for next_state, w in rows[s]:
            result[next_state] += mass * w
    assert sum(result.values()) == denominator * sum(law.values())
    return result


@cache
def samples(counts, sample_size):
    n = sum(counts)
    if sample_size == n:
        return ((counts, 1),)
    result = []
    for draw in product(*(range(min(x, sample_size) + 1) for x in counts)):
        if sum(draw) == sample_size:
            w = 1
            for x, y in zip(counts, draw):
                w *= comb(x, y)
            result.append((draw, w))
    assert sum(w for _, w in result) == comb(n, sample_size)
    return tuple(result)


def observe(law, sample_size):
    observed = Counter()
    for (counts, _seen), mass in law.items():
        for draw, weight in samples(counts, sample_size):
            observed[draw] += mass * weight
    return observed


def shape_statistics(node, below):
    """Suppress all unary vertices on the descendant tree of the observed support."""
    children = [k for k in TREE.children[node] if below[k]]
    if not children:
        return 1, 0, 0
    if len(children) == 1:
        return shape_statistics(children[0], below)
    (l, sl, cl), (r, sr, cr) = (shape_statistics(k, below) for k in children)
    return l + r, sl + sr + l + r, cl + cr + abs(l - r)


def entropy_key(below):
    """Prime-exponent coefficients of log2(prime) in J1; exact for integral counts."""
    coefficient = Counter()
    depth_sum = 0
    for v, children in TREE.children.items():
        sizes = [below[k] for k in children if below[k]]
        depth_sum += sum(sizes)
        if len(sizes) == 2:
            for value, sign in ((sum(sizes), 1), (sizes[0], -1), (sizes[1], -1)):
                for prime in (2, 3, 5, 7):  # M=8 is fixed in this experiment.
                    z = value
                    while z % prime == 0:
                        coefficient[prime] += sign * value
                        z //= prime
    return tuple(Q(coefficient[p], depth_sum) if depth_sum else 0 for p in (2, 3, 5, 7))


class Scores(NamedTuple):
    b: Q
    f: Q
    c: Q | None
    baseline: tuple
    j1: tuple


@cache
def scores(counts):
    n = sum(counts)
    p = tuple(Q(x, n) for x in counts)
    below = TREE.subtree_masses(dict(enumerate(counts)))
    wstar = (1 - sum(x**3 for x in p)) / 3
    combined = split = numerator = raw_distance = Q(0)
    for x, y in PAIRS:
        if not (counts[x] and counts[y]):
            continue
        raw_distance += p[x] * p[y] * TREE.distance[x, y]
        weight = p[x] * p[y] * sum(z * d for z, d in zip(p, ANCHORS[x, y]))
        combined += weight
        if (x, y) in TREE.sides:
            i, j = TREE.sides[x, y]
            split += weight
            numerator += weight * evenness(below[i], below[j])
    assert combined == wstar
    b = numerator / wstar if wstar else Q(0)
    f = split / wstar if wstar else Q(0)
    c = numerator / split if split else None
    assert c is None and b == f == 0 or c is not None and f * c == b
    pd = sum(TREE.length[k] for k in TREE.length if below[k])
    leaves, sackin, colless = shape_statistics(0, below)
    baseline = (sum(x > 0 for x in counts), leaves, sackin, colless, pd, 2 * raw_distance)
    return Scores(b, f, c, baseline, entropy_key(below))


FEATURES = {
    "B": lambda s: s.b,
    "FC": lambda s: (s.f, s.c),
    "base": lambda s: s.baseline,
    "base+B": lambda s: (s.baseline, s.b),
    "base+FC": lambda s: (s.baseline, s.f, s.c),
    "base+J": lambda s: (s.baseline, s.j1),
    "base+J+FC": lambda s: (s.baseline, s.j1, s.f, s.c),
}


def push(law, feature):
    result = Counter()
    for counts, mass in law.items():
        result[feature(scores(counts))] += mass
    return result


def normalized(law):
    total = sum(law.values())
    return {key: Q(value, total) for key, value in law.items()}


def accuracy_info(laws):
    laws = [normalized(law) for law in laws]
    k = len(laws)
    accuracy = Q(0)
    information = 0.0
    for atom in set().union(*laws):
        column = [law.get(atom, 0) for law in laws]
        total = sum(column)
        accuracy += max(column) / k
        information += sum(float(p / k) * log2(float(k * p / total)) for p in column if p)
    return float(accuracy), information


def describe(law):
    law = normalized(law)
    defined = sum(p for x, p in law.items() if scores(x).c is not None)
    mean_b = sum(p * scores(x).b for x, p in law.items())
    mean_f = sum(p * scores(x).f for x, p in law.items())
    c_num = sum(p * scores(x).c for x, p in law.items() if scores(x).c is not None)
    return (float(mean_b), float(mean_f), float(c_num / defined) if defined else None,
            float(1 - defined),
            float(sum(p for x, p in law.items() if x[3] and x[4])),
            float(sum(p for x, p in law.items() if 2 * x[2] > sum(x))))


def regime_at(model, t):
    if model == "replace":
        return "sweep" if t < SWITCH else "late"
    return model


def snapshots(model, times, strength):
    population = {(INITIAL, 0): 1}
    for t in range(max(times) + 1):
        if t in times:
            yield t, population
        if t < max(times):
            population = advance(population, *kernel(population, regime_at(model, t), strength))


def longitudinal(model, t1, t2, size, strength):
    """Two nondestructive, conditionally independent hypergeometric draws on one trajectory."""
    law = next(snapshots(model, [t1], strength))[1]
    channels = defaultdict(Counter)
    for state, mass in law.items():
        for draw, weight in samples(state[0], size):
            channels[draw][state] += mass * weight
    for t in range(t1, t2):
        states = set().union(*channels.values())
        common_kernel = kernel(states, regime_at(model, t), strength)
        channels = {draw: advance(row, *common_kernel) for draw, row in channels.items()}
    return {(first, last): weight for first, row in channels.items()
            for last, weight in observe(row, size).items()}


def panel_report(t1, t2, size, strength):
    panel = [longitudinal(model, t1, t2, size, strength) for model in MODELS]
    print(f"two snapshots ({t1},{t2}) sample={size}")
    for name, feature in FEATURES.items():
        laws = []
        for joint in panel:
            seen = Counter()
            for (first, last), weight in joint.items():
                seen[feature(scores(first)), feature(scores(last))] += weight
            laws.append(seen)
        acc, info = accuracy_info(laws)
        print(f"{name:14} {acc:.8f}     {info:.8f}")


def rounded_bin(value, step):
    return (value / step + Q(1, 2)) // 1


def entropy_at_least(key, boundary):
    # J1 >= h iff the integer-scaled prime exponents in J1-h give product >= 1.
    coefficients = (key[0] - boundary, *key[1:])
    multiple = lcm(*(v.denominator for v in coefficients))
    left = right = 1
    for prime, value in zip((2, 3, 5, 7), coefficients):
        exponent = int(value * multiple)
        if exponent > 0:
            left *= prime**exponent
        elif exponent < 0:
            right *= prime**(-exponent)
    return left >= right


@cache
def entropy_bin(key, step):
    low, high = 0, rounded_bin(Q(1), step)
    while low < high:
        middle = (low + high + 1) // 2
        boundary = (middle - Q(1, 2)) * step
        if entropy_at_least(key, boundary):
            low = middle
        else:
            high = middle - 1
    return low


def grid_report(t, size, strength, steps):
    laws = [observe(next(snapshots(model, [t], strength))[1], size) for model in MODELS]
    for step in steps:
        def baseline(s):
            rounded_q = rounded_bin(s.baseline[-1], step)
            return (*s.baseline[:-1], rounded_q, entropy_bin(s.j1, step))

        def factors(s):
            c = rounded_bin(s.c, step) if s.c is not None else None
            return rounded_bin(s.f, step), c

        grid = {
            "base+J": baseline,
            "base+J+B": lambda s: (baseline(s), rounded_bin(s.b, step)),
            "base+J+FC": lambda s: (baseline(s), factors(s)),
            "base+J+B+FC": lambda s: (baseline(s), rounded_bin(s.b, step), factors(s)),
        }
        print(f"grid={step} t={t} sample={size}")
        for name, feature in grid.items():
            acc, info = accuracy_info([push(law, feature) for law in laws])
            print(f"{name:14} {acc:.8f}     {info:.8f}")


def fibers(size):
    counts = [v for v in product(range(size + 1), repeat=5) if sum(v) == size]
    for name in ("B", "base", "base+J"):
        groups = defaultdict(set)
        for v in counts:
            s = scores(v)
            groups[FEATURES[name](s)].add((s.f, s.c))
        refined = sum(len(row) for row in groups.values())
        split = sum(len(row) > 1 for row in groups.values())
        print(f"m={size} {name}: {len(counts)} counts, {len(groups)} classes,"
              f" {split} divided by (F,C), {refined} refined classes")


def digest(args):
    census = sum(INITIAL)
    sizes = sorted(set((args.sample, census)), reverse=True)
    snap = {model: dict(snapshots(model, args.times, args.strength)) for model in MODELS}
    for t in args.times:
        for size in sizes:
            laws = [observe(snap[model][t], size) for model in MODELS]
            print(f"t={t} sample={size}")
            print("model        E[B]      E[F]  E[C|split]   Pr(no split)   Pr(c,d>0)  Pr(b>half)")
            for model, law in zip(MODELS, laws):
                values = describe(law)
                print(model.ljust(9), *(f"{x:10.6f}" if x is not None else "        NA" for x in values))
            print("observation    MAP accuracy   information (bits)")
            for name, feature in FEATURES.items():
                accuracy, info = accuracy_info([push(law, feature) for law in laws])
                print(f"{name:14} {accuracy:.8f}     {info:.8f}")
            print()
    if args.pairs:
        seen = [observe(snap[model][args.times[-1]], args.sample) for model in MODELS]
        for (a, u), (b, v) in combinations(zip(MODELS, seen), 2):
            laws = [push(law, FEATURES["FC"]) for law in (u, v)]
            accuracy, _ = accuracy_info(laws)
            print(f"{a}/{b} TV(FC)={2 * accuracy - 1:.8f}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--times", type=int, nargs="+", default=TIMES)
    parser.add_argument("--sample", type=int, default=4)
    parser.add_argument("--strength", type=int, default=3)
    parser.add_argument("--law", choices=MODELS, help="emit all joint atoms for the last time")
    parser.add_argument("--pairs", action="store_true", help="pairwise TV for FC at the last time")
    parser.add_argument("--panel", type=int, nargs=2, metavar=("T1", "T2"),
                        help="two snapshots on the same population with nondestructive sampling")
    parser.add_argument("--fibers", action="store_true", help="exhaust all abundance allocations")
    parser.add_argument("--grid", type=Q, nargs="+", metavar="STEP",
                        help="round measured scores to fixed absolute steps, including J1 and Rao Q")
    args = parser.parse_args()
    if min(args.times) < 0 or not 1 <= args.sample <= sum(INITIAL) or args.strength < 0:
        parser.error("times and strength must be nonnegative, sample must be in [1,8]")
    args.times = sorted(set(args.times))
    if args.grid:
        if min(args.grid) <= 0:
            parser.error("grid steps must be positive")
        grid_report(max(args.times), args.sample, args.strength, args.grid)
    elif args.fibers:
        fibers(args.sample)
    elif args.panel:
        t1, t2 = args.panel
        if not 0 <= t1 < t2:
            parser.error("panel requires 0 <= T1 < T2")
        panel_report(t1, t2, args.sample, args.strength)
    elif args.law:
        t = max(args.times)
        law = dict(snapshots(args.law, [t], args.strength))[t]
        observed = observe(law, args.sample)
        joint = normalized(push(observed, lambda s: (s.b, s.f, s.c)))
        print("B,F,C,probability")
        for (b, f, c), mass in sorted(joint.items(), key=lambda row: row[0][:2]):
            print(f"{b},{f},{c if c is not None else 'NA'},{mass}")
    else:
        digest(args)


if __name__ == "__main__":
    main()
