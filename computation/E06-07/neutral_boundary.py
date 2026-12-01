"""Monte Carlo for the fixed-u neutral boundary law with one GEM(0,1) per vertex.

An environment is shared by all pairs in a replicate. Its stick breaks and
Bernoulli edge marks are assigned once, when first needed. Only environments are
independent units for the reported standard error. Python standard library.
"""
import argparse
from math import exp, expm1, fsum, log, sqrt
from random import Random
from statistics import mean, quantiles, variance


class Edge:
    __slots__ = ("cut", "log_mass", "marked", "below")

    def __init__(self, cut, mass, marked):
        self.cut = cut                  # upper endpoint in the parent's local [0,1]
        self.log_mass = log(mass)       # fraction of this parent's boundary mass
        self.marked = marked
        self.below = Vertex()


class Vertex:
    __slots__ = ("edges", "remainder")

    def __init__(self):
        self.edges = []
        self.remainder = 1.0

    def locate(self, ticket, environment, u):
        for edge in self.edges:
            if ticket < edge.cut:
                return edge
        while True:
            # A uniform *remaining fraction* leaves another independent GEM tail.
            fraction = environment.random()
            if fraction == 0.0:
                continue
            mass = self.remainder * fraction
            self.remainder *= 1.0 - fraction
            edge = Edge(1.0 - self.remainder, mass, environment.random() < u)
            self.edges.append(edge)
            if ticket < edge.cut:
                return edge


def first_mark_mass(edge, environment, draws, u):
    total = edge.log_mass
    while not edge.marked:
        edge = edge.below.locate(draws.random(), environment, u)
        total += edge.log_mass
    return total


def pair_score(root, environment, draws, u):
    node = root
    while True:
        left = node.locate(draws.random(), environment, u)
        right = node.locate(draws.random(), environment, u)
        if left is not right:
            break
        node = left.below
    # The common prefix cancels. Each divergent edge itself may be the first mark.
    a = first_mark_mass(left, environment, draws, u)
    b = first_mark_mass(right, environment, draws, u)
    ratio = exp(-abs(a - b))
    return 4 * ratio / (1 + ratio) ** 2


def shift_mean(y):
    """Four times the autocorrelation of the unit logistic density at y >= 0."""
    if y < 0.05:
        square = y * y
        return 2/3 + square * (-1/15 + square * (1/252 - square/5400))
    q = exp(-y)
    difference = -expm1(-y)
    return 4 * q * ((2 - difference) * y - 2 * difference) / difference**3


def annealed_mean(u, panels=4096):
    """One-dimensional Simpson quadrature, independent of the random tree code."""
    if u == 1:
        return 2 / 3
    if panels < 2 or panels % 2:
        raise ValueError("an even positive number of Simpson panels is required")
    # g(y) <= 5 y exp(-y) on y >= 48, so the omitted integral is < 4e-19.
    upper = 48.0
    step = upper / panels

    def integrand(y):
        return u * exp(-u * y) * shift_mean(y)

    interior = fsum((4 if k % 2 else 2) * integrand(step * k) for k in range(1, panels))
    integral = step * (integrand(0) + interior + integrand(upper)) / 3
    return 2 * u**2 / 3 + (1 - u**2) * integral


def simulate(u, replicates, pairs, seed):
    master = Random(seed)
    estimates, variances = [], []
    for _ in range(replicates):
        environment = Random(master.getrandbits(128))
        draws = Random(master.getrandbits(128))
        root = Vertex()
        scores = [pair_score(root, environment, draws, u) for _ in range(pairs)]
        estimates.append(mean(scores))
        variances.append(variance(scores) / pairs)
    between = variance(estimates)
    # E(sample variance of replicate means) = Var(Z) + E[Var(score|env)]/pairs.
    return (mean(estimates), sqrt(between / replicates), between - mean(variances),
            sqrt(mean(variances)), quantiles(estimates, n=10, method="inclusive"))


def check():
    env, draws = Random(11), Random(71)
    root = Vertex()
    left = root.locate(0.2, env, 1.0)
    right = root.locate(0.9, env, 1.0)
    assert left is root.locate(0.2, env, 1.0) and left is not right
    assert left.marked and right.marked
    assert first_mark_mass(left, env, draws, 1.0) == left.log_mass
    # A marked edge above the split must have no effect. Below the split the
    # left ray first hits a mark at its *second* edge, the right at its first.
    fixed = Vertex()
    common = Edge(1.0, 1.0, True)
    fixed.edges = [common]
    a, b = Edge(0.75, 0.75, False), Edge(1.0, 0.25, True)
    common.below.edges = [a, b]
    a.below.edges = [Edge(0.5, 0.5, True), Edge(1.0, 0.5, True)]

    class Tickets:
        random = iter((0.2, 0.3, 0.1, 0.9, 0.4)).__next__

    expected = 4 * 0.375 * 0.25 / (0.375 + 0.25)**2
    assert abs(pair_score(fixed, env, Tickets(), 0.5) - expected) < 1e-14
    for u, reference in ((0.25, 0.3461977), (0.5, 0.5172175), (1, 2/3)):
        mu = annealed_mean(u)
        assert abs(mu - reference) < 5e-8
        assert abs(mu - annealed_mean(u, 8192)) < 1e-9
    result = simulate(1.0, 160, 128, 20261127)
    assert abs(result[0] - 2 / 3) <= 5 * result[1]
    print(f"u=1 check: E[Z]={result[0]:.6f}, environment SE={result[1]:.6f}, theory=2/3")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--u", type=float, nargs="+", default=[0.25, 0.5, 1.0])
    parser.add_argument("--replicates", type=int, default=256, help="independent environments")
    parser.add_argument("--pairs", type=int, default=256, help="independent pairs per environment")
    parser.add_argument("--seed", type=int, default=20261127)
    parser.add_argument("--check", action="store_true", help="run deterministic and u=1 checks")
    args = parser.parse_args()
    if any(not 0 < u <= 1 for u in args.u) or min(args.replicates, args.pairs) < 2:
        parser.error("require 0 < u <= 1, at least two environments and two pairs per environment")
    if args.check:
        check()
        return
    print(f"environments={args.replicates} pairs/environment={args.pairs} seed={args.seed}")
    print("u      E[Z]_MC   MC_SE     integral     diff/SE     Var(Z)*   within_RMSE"
          "  p10(hat Z) p50(hat Z) p90(hat Z)")
    for u in args.u:
        mu, se, var_z, within, q = simulate(u, args.replicates, args.pairs, args.seed)
        reference = annealed_mean(u)
        discrepancy = f"{(mu-reference)/se:9.3f}" if se else "       NA"
        print(f"{u:5.3f}  {mu:.6f}  {se:.6f}  {reference:.8f}  {discrepancy}"
              f"   {var_z:.6f}   {within:.6f}     "
              f"{q[0]:.6f}  {q[4]:.6f}  {q[8]:.6f}")
    print("* Between-environment variance after subtracting the estimated within-pair contribution.")
    print("Percentiles describe finite-pair environment estimates; MC_SE uses independent environments.")


if __name__ == "__main__":
    main()
