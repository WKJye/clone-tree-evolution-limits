"""Independent cell-by-cell history enumeration for both finite recursions."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from finite_types import Model, Node, enumerate_law, hit_probability, summarize
from rare_check import projected_law
from root_limit import example_model, local_score, root_approximation


def labelled_history(target, limit, model, founder, growth=0, h=None):
    """Expand labelled cells and never prune stored historical clone vertices."""
    hit = defaultdict(F)
    extinct = unresolved = F(0)
    discounted_mass = discounted_lo = discounted_hi = F(0)

    def visit(live, kinds, mothers, depth, mass, discounted):
        nonlocal extinct, unresolved, discounted_mass, discounted_lo, discounted_hi
        if not live:
            extinct += mass
            return
        if len(live) == target:
            counts = Counter(live)
            built, sizes = {}, {}
            for clone in reversed(range(len(kinds))):
                children = [i for i in built if mothers[i] == clone and sizes[i]]
                sizes[clone] = counts[clone] + sum(sizes[i] for i in children)
                built[clone] = Node(kinds[clone], counts[clone],
                                    tuple(sorted(built[i] for i in children)))
            hit[built[0]] += mass
            if h is not None:
                reward = discounted * sum(h[kinds[cell]] for cell in live) / h[founder]
                scores = local_score(tuple(sorted(sizes[i] for i in sizes if mothers[i] == 0 and sizes[i])))
                discounted_mass += reward
                discounted_lo += reward * scores[0]
                discounted_hi += reward * scores[1]
            return
        if depth == limit:
            unresolved += mass
            return
        rate = sum(model.birth[kinds[c]] + model.death[kinds[c]] for c in live)

        def branch(cells, types, parents, q):
            if q:
                visit(cells, types, parents, depth + 1, mass * q / rate,
                      discounted * q / (rate + growth))

        for position, clone in enumerate(live):
            i = kinds[clone]
            branch(live[:position] + live[position+1:], kinds, mothers, model.death[i])
            marked = model.birth[i] * model.mutation[i]
            branch(live + (clone,), kinds, mothers, model.birth[i] - marked)
            for j, p in enumerate(model.transition[i]):
                branch(live + (len(kinds),), kinds + (j,), mothers + (clone,), marked * p)

    visit((0,), (founder,), (None,), 0, F(1), F(1))
    tilted = discounted_lo, discounted_hi + 1 - discounted_mass, 1 - discounted_mass
    return dict(hit), extinct, unresolved, tilted


def check_microscopic():
    marked = example_model()
    partial = Model((1, 2), (F(1, 5), F(1, 3)), (F(1, 3), F(1, 2)),
                    ((F(1, 4), F(3, 4)), (F(1, 5), F(4, 5))))
    for model in (marked, partial):
        for founder in (0, 1):
            for n, steps in ((2, 4), (3, 5), (4, 5)):
                hit, extinct, unresolved, tilted = labelled_history(n, steps, model, founder, 1, (1, 2))
                law = enumerate_law(n, steps, model, founder)
                assert (hit, extinct, unresolved) == (law.hit, law.extinct, law.unresolved)
                if model == marked:
                    assert root_approximation(model, founder, n, steps, 1, (1, 2)) == tilted


def check_gambler_and_selection():
    # Independently solve the N=3 hitting probabilities by regeneration at one cell.
    model = example_model()
    b, d = model.birth, model.death
    success, back = [], []
    for i in (0, 1):
        directly = F(0)
        return_to = [F(0), F(0)]
        for j, p in enumerate(model.transition[i]):
            weight = p * b[i] / (b[i] + d[i])
            rate = b[i] + d[i] + b[j] + d[j]
            directly += weight * (b[i] + b[j]) / rate
            return_to[i] += weight * d[j] / rate
            return_to[j] += weight * d[i] / rate
        success.append(directly)
        back.append(return_to)
    determinant = (1-back[0][0]) * (1-back[1][1]) - back[0][1] * back[1][0]
    first = (success[0] * (1-back[1][1]) + back[0][1] * success[1]) / determinant
    assert first == F(262, 441) == hit_probability(3, model)
    # The N=3 two-birth paths attaining a two-leaf star use the founder twice.
    law = enumerate_law(3, 2, model)
    stars = sum(mass for tree, mass in law.hit.items() if len(tree.children) == 2)
    expected = sum(model.transition[0][j] * b[0] / (b[0]+d[0]) *
                   b[0] / (b[0]+d[0]+b[j]+d[j]) for j in (0, 1))
    assert stars == expected
    # The truly neutral total-count chain reduces to the gambler's-ruin law.
    neutral = Model((2, 2), (1, 1), F(1, 3), model.transition)
    for n in range(2, 11):
        assert hit_probability(n, neutral) == (1-F(1, 2)) / (1-F(1, 2)**n)
    small = summarize(law, F(1, 2))
    longer = summarize(enumerate_law(3, 6, model), F(1, 2))
    for field in ("mean", "second_moment", "variance", "cdf"):
        left, right = getattr(small, field)
        low, high = getattr(longer, field)
        assert left <= low <= high <= right


def check_rare_projection_and_mixture():
    # N=3, founder has b=2,d=1,u=1/3, the two mutant types only die.
    # Every return to a single founder restarts the experiment. One excursion
    # succeeds with the conditional outcomes accumulated below.
    direct_success = F(4, 9) * F(2, 3)
    direct_star = F(0)
    return_mass = F(4, 9) * F(1, 3)
    for death in (1, 2):
        direct_success += F(1, 9) * F(2, 3 + death)
        direct_star += F(1, 9) * F(2, 3) / (3 + death)
        return_mass += F(1, 9) * F(death, 3 + death)
    exact_hit = direct_success / (1 - return_mass)
    exact_mean = direct_star / direct_success
    baseline, _ = projected_law(3, 3, 100)
    for bounds, value in ((baseline.hit, exact_hit), (baseline.mean, exact_mean),
                          (baseline.variance, exact_mean * (1-exact_mean))):
        assert bounds[0] <= value <= bounds[1]

    alpha, beta = F(1, 2), F(1, 8)
    faster = alpha / (1 + alpha)
    either = (alpha + beta) / (1 + alpha + beta)
    assert faster / either == F(13, 15)
    assert 2 * (F(9, 2**8) + F(1, 2**8)) == F(5, 64)
    assert (F(1, 2) - F(5, 64)) / 3 == F(9, 64) > F(1, 8)


if __name__ == "__main__":
    check_microscopic()
    check_gambler_and_selection()
    check_rare_projection_and_mixture()
    print("Verified 12 labelled-cell tree laws and 6 discounted root laws exactly; "
          "N=3 regeneration, star probabilities, 9 neutral targets, moment/CDF bounds, "
          "rare projection and the reducible mixing weights passed.")
