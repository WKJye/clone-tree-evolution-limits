"""Exact finite contrasts for the E06/E07 comparison with diversity indices."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "E07-2"))
from verify_balance import Tree, anchored_distance, normalize, pair_sums


def scores(tree, masses):
    numerator, total = pair_sums(tree, masses, "averaged")
    assert total == (1 - sum(p**3 for p in masses.values())) / 3
    split = Q(0)
    for x, y in combinations(masses, 2):
        if (x, y) in tree.sides:
            kernel = sum(p * anchored_distance(tree, x, y, z) for z, p in masses.items())
            split += masses[x] * masses[y] * kernel
    return (split / total if total else Q(0),
            numerator / split if split else None,
            numerator / total if total else Q(0))


def edge_profile(tree, masses):
    subtree = tree.subtree_masses(masses)
    return Counter((tree.height[parent], tree.length[v], subtree[v])
                   for v, parent in tree.parent.items() if parent is not None)


def node_profile(tree, masses):
    subtree = tree.subtree_masses(masses)
    return Counter((masses.get(v, 0), tuple(sorted(subtree[c] for c in children)))
                   for v, children in tree.children.items() if children)


def shape(tree):
    leaves = [x for x, children in tree.children.items() if not children]
    sackin = sum(len(tree.path[x]) - 1 for x in leaves)
    sizes = tree.subtree_masses(dict.fromkeys(leaves, 1))
    colless = 0
    for children in tree.children.values():
        if children:
            left, right = children
            colless += abs(sizes[left] - sizes[right])
    return sackin, colless


def five_leaf_examples():
    parents = {"r": None, "x": "r", "y": "r", "a": "x", "b": "x",
               "c": "y", "z": "y", "d": "z", "e": "z"}
    lengths = {v: (2 if v in ("x", "c") else 1) for v in parents if v != "r"}
    tree = Tree(parents, lengths)
    assert shape(tree) == (12, 2) and sum(lengths.values()) == 10
    assert all(tree.height[v] == 3 for v in "abcde")
    examples = [
        ((2, 1, 1), (0, 1, 3), 2, Q(88, 25),
         ((Q(50, 53), Q(97987, 105000), Q(97987, 111300)),
          (Q(449, 477), Q(880951, 942900), Q(880951, 1001700)))),
        ((0, 1, 3), (0, 2, 2), 1, Q(100, 27),
         ((Q(1), Q(30109183, 32319000), Q(30109183, 32319000)),
          (Q(1), Q(10025707, 10773000), Q(10025707, 10773000)))),
    ]
    for first, second, c_mass, expected_rao, expected_scores in examples:
        baseline = None
        for x, z, expected in ((first, second, expected_scores[0]),
                               (second, first, expected_scores[1])):
            masses = normalize(dict(zip("xabzdec", (*x, *z, c_mass))))
            edge = edge_profile(tree, masses)
            current = (edge, node_profile(tree, masses), sorted(masses.values()))
            if baseline is None:
                baseline = current
            else:
                assert baseline == current
            rao = 2 * pair_sums(tree, masses, "path")[1]
            assert rao == expected_rao == 2 * sum(n * length * s * (1 - s)
                                                 for (_, length, s), n in edge.items())
            assert scores(tree, masses) == expected
            print(f"five leaves, weights {x}, {z}, c={c_mass}: "
                  f"Rao={rao}; F,C,B={','.join(map(str, expected))}")


def root_and_product_examples():
    masses = normalize({"a": 2, "b": 1, "c": 1})
    for outgroup, expected in (("a", Q(1)), ("b", Q(196, 243))):
        parents = {"r": None, "v": "r",
                   **{i: ("r" if i == outgroup else "v") for i in masses}}
        lengths = {i: (Q(1, 2) if i in (outgroup, "v") else Q(1))
                   for i in parents if i != "r"}
        tree = Tree(parents, lengths)
        assert sum(lengths.values()) == 3 and shape(tree) == (5, 1)
        assert all(tree.distance[x, y] == 2 for x, y in combinations(masses, 2))
        assert 2 * pair_sums(tree, masses, "path")[1] == Q(5, 4)
        assert scores(tree, masses) == (1, expected, expected)
    tree = Tree({"r": None, "a": "r", "b": "r"}, {"a": 1, "b": 1})
    assert scores(tree, normalize({"a": 1, "b": 5})) == (1, Q(5, 9), Q(5, 9))
    assert scores(tree, normalize({"r": 1, "a": 2, "b": 2})) == (Q(5, 9), 1, Q(5, 9))
    assert scores(tree, normalize({"r": 1, "a": 2})) == (0, None, 0)
    assert scores(tree, {"r": Q(1)}) == (0, None, 0)
    print("rerooting, equal-product contrasts and undefined conditional scores verified")


def converse_examples():
    trees = [
        ({"r": None, "u": "r", "v": "r", "a": "u", "b": "u", "c": "v", "d": "v"},
         (8, 0)),
        ({"r": None, "a": "r", "u": "r", "b": "u", "v": "u", "c": "v", "d": "v"},
         (9, 3)),
    ]
    for parents, expected_shape in trees:
        for scale in (1, 3):
            tree = Tree(parents, {v: scale for v in parents if v != "r"})
            masses = {v: Q(1, 2**(len(tree.path[v]) - 1)) for v in "abcd"}
            assert sum(masses.values()) == 1
            assert shape(tree) == expected_shape and scores(tree, masses) == (1, 1, 1)
            assert sum(tree.length.values()) == scale * 6
            rao = 2 * pair_sums(tree, masses, "path")[1]
            if scale == 1:
                initial_rao = rao
            else:
                assert rao == scale * initial_rao
    print("four-leaf shape and length-scale converse examples verified")


if __name__ == "__main__":
    five_leaf_examples()
    root_and_product_examples()
    converse_examples()
