import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Fin

/-! Rooted trees with unit leaf weights, zero internal weights, and no unary
vertices. The ordering of children is inessential to all quantities below. -/

namespace Broom

open scoped BigOperators

noncomputable section

def h (n : ℕ) : ℝ := (n : ℝ) * Real.log (n : ℝ)

def rootCost {d : ℕ} (s : Fin d → ℕ) : ℝ :=
  (h (∑ i, s i) - ∑ i, h (s i)) / Real.log (d : ℝ)

def GoodSplit {d : ℕ} (s : Fin d → ℕ) : Prop :=
  (∀ i, s i = 1) ∨ (d = 2 ∧ ∃ j, ∀ i, i ≠ j → s i = 1)

inductive Tree : Type
  | leaf
  | node (k : ℕ) (child : Fin (k + 2) → Tree)

namespace Tree

def leaves : Tree → ℕ :=
  Tree.rec 1 (fun _ _ count => ∑ i, count i)

def A : Tree → ℝ :=
  Tree.rec 0 (fun _ child score => rootCost (fun i => (child i).leaves) + ∑ i, score i)

def B : Tree → ℝ :=
  Tree.rec 0 (fun _ child score => ((∑ i, (child i).leaves : ℕ) : ℝ) + ∑ i, score i)

def J (t : Tree) : ℝ := t.A / t.B

def IsBroom : Tree → Prop :=
  Tree.rec True (fun k child broom =>
    (∀ i, child i = .leaf) ∨
    (k = 0 ∧ ∃ j, broom j ∧ ∀ i, i ≠ j → child i = .leaf))

end Tree

structure Certificate (r : ℝ) (v : ℕ → ℝ) : Prop where
  one : v 1 = 0
  node : ∀ {d : ℕ}, 2 ≤ d → ∀ (s : Fin d → ℕ), (∀ i, 1 ≤ s i) →
    v (∑ i, s i) ≤ rootCost s + (∑ i, v (s i)) - r * (∑ i, s i : ℕ)
  rigid : ∀ {d : ℕ}, 2 ≤ d → ∀ (s : Fin d → ℕ), (∀ i, 1 ≤ s i) →
    v (∑ i, s i) = rootCost s + (∑ i, v (s i)) - r * (∑ i, s i : ℕ) → GoodSplit s
  attain : ∀ m, 1 ≤ m → ∃ t : Tree, t.leaves = m ∧ t.A - r * t.B = v m

end
end Broom
