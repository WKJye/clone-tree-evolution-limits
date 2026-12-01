import WeightedBroom
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! Weighted branch costs and local resolutions for E01–E03.
The binary constructors are ordered for the proof; rotations and reversals preserve
the multiset of weights. Under a constrained skeleton the results apply separately
to each completely resolved branch, with original child-subtree masses as weights. -/

noncomputable section
namespace ExtensionExtrema
open Finset

abbrev Weight := {x : ℝ // 0 < x}

inductive Binary where
  | leaf (weight : Weight)
  | fork (left right : Binary)

namespace Binary

def weights : Binary → Multiset ℝ
  | .leaf w => {w.val}
  | .fork l r => l.weights + r.weights

def mass : Binary → ℝ
  | .leaf w => w.val
  | .fork l r => l.mass + r.mass

def cost : Binary → ℝ
  | .leaf _ => 0
  | .fork l r => l.cost + r.cost + (l.mass + r.mass)

def weightedDepth (d : ℕ) : Binary → ℝ
  | .leaf w => d * w.val
  | .fork l r => weightedDepth (d+1) l + weightedDepth (d+1) r

theorem depth_eq_cost (t : Binary) (d : ℕ) :
    t.weightedDepth d = t.cost + d * t.mass := by
  induction t generalizing d with
  | leaf w => simp [weightedDepth, cost, mass]
  | fork l r il ir =>
    simp only [weightedDepth, il, ir, cost, mass, Nat.cast_add, Nat.cast_one]
    ring

def potential (x : ℝ) : ℝ := x * Real.log x / Real.log 2

def numerator : Binary → ℝ
  | .leaf _ => 0
  | .fork l r => l.numerator + r.numerator +
      (potential (l.mass+r.mass) - potential l.mass - potential r.mass)

theorem numerator_eq (t : Binary) :
    t.numerator = potential t.mass - (t.weights.map potential).sum := by
  induction t with
  | leaf w => simp [numerator, mass, weights]
  | fork l r il ir =>
    simp [numerator, weights, mass, il, ir]
    ring

theorem mass_eq_sum (t : Binary) : t.mass = t.weights.sum := by
  induction t with
  | leaf w => simp [mass, weights]
  | fork l r il ir => simp [mass, weights, il, ir]

theorem numerator_eq_of_weights {s t : Binary} (h : s.weights = t.weights) :
    s.numerator = t.numerator := by rw [numerator_eq, numerator_eq, mass_eq_sum, mass_eq_sum, h]

theorem mass_pos (t : Binary) : 0 < t.mass := by
  induction t with
  | leaf w => exact w.property
  | fork l r il ir => exact add_pos il ir

def Comb : Binary → Prop
  | .leaf _ => True
  | .fork (.leaf _) r => r.Comb
  | .fork l (.leaf _) => l.Comb
  | .fork (.fork _ _) (.fork _ _) => False

private theorem improver_of_forks (a b c d : Binary) :
    ∃ s : Binary, s.weights = (fork (fork a b) (fork c d)).weights ∧
      (fork (fork a b) (fork c d)).cost < s.cost := by
  by_cases h : (fork a b).mass ≤ (fork c d).mass
  · refine ⟨fork a (fork b (fork c d)), ?_, ?_⟩
    · simp only [weights]; abel
    · simp only [mass] at h
      simp only [cost, mass]; linarith [b.mass_pos]
  · refine ⟨fork c (fork d (fork a b)), ?_, ?_⟩
    · simp only [weights]; abel
    · simp only [mass] at h
      simp only [cost, mass]; linarith [d.mass_pos]

/-- Every non-comb has a strictly more costly binary tree with the same leaf masses. -/
theorem exists_cost_improvement (t : Binary) (h : ¬t.Comb) :
    ∃ s : Binary, s.weights = t.weights ∧ t.cost < s.cost := by
  induction t with
  | leaf w => exact (h trivial).elim
  | fork l r il ir =>
    cases l with
    | leaf w =>
      have hn : ¬ r.Comb := by cases r <;> simp_all [Comb]
      obtain ⟨s, he, hi⟩ := ir hn
      have hm : s.mass = r.mass := by rw [s.mass_eq_sum, r.mass_eq_sum, he]
      exact ⟨fork (.leaf w) s, by simp [weights, he], by simpa [cost, hm] using hi⟩
    | fork a b =>
      cases r with
      | leaf w =>
        obtain ⟨s, he, hi⟩ := il h
        have hm : s.mass = (fork a b).mass := by rw [s.mass_eq_sum, mass_eq_sum (fork a b), he]
        refine ⟨fork s (.leaf w), by change s.weights + _ = (fork a b).weights + _; rw [he], ?_⟩
        change (fork a b).cost + _ + _ < s.cost + _ + _
        rw [hm]; linarith
      | fork c d => exact improver_of_forks a b c d

theorem comb_of_cost_max (t : Binary)
    (h : ∀ s : Binary, s.weights = t.weights → s.cost ≤ t.cost) : t.Comb := by
  by_contra hn
  obtain ⟨s, he, hi⟩ := t.exists_cost_improvement hn
  exact (not_lt_of_ge (h s he)) hi

private theorem fork_gain_pos (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    0 < potential (x+y) - potential x - potential y := by
  have hh := WeightedBroom.gain_pos hx hy
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  simpa [potential, WeightedBroom.h, ← sub_div] using (div_pos hh hp)

theorem numerator_nonneg (t : Binary) : 0 ≤ t.numerator := by
  induction t with
  | leaf => exact le_rfl
  | fork l r il ir =>
    exact add_nonneg (add_nonneg il ir) (fork_gain_pos _ _ l.mass_pos r.mass_pos).le

theorem fork_num_pos (l r : Binary) : 0 < (fork l r).numerator :=
  add_pos_of_nonneg_of_pos (add_nonneg l.numerator_nonneg r.numerator_nonneg)
    (fork_gain_pos _ _ l.mass_pos r.mass_pos)

theorem cost_nonneg (t : Binary) : 0 ≤ t.cost := by
  induction t with
  | leaf => exact le_rfl
  | fork l r il ir => exact add_nonneg (add_nonneg il ir) (add_pos l.mass_pos r.mass_pos).le

theorem fork_cost_pos (l r : Binary) : 0 < (fork l r).cost :=
  add_pos_of_nonneg_of_pos (add_nonneg l.cost_nonneg r.cost_nonneg) (add_pos l.mass_pos r.mass_pos)

def score (t : Binary) := t.numerator / t.cost

/-- Every minimizer among all *binary* trees with a fixed multiset of positive
leaf masses is a comb, even when masses repeat. -/
theorem comb_of_score_min (t : Binary)
    (hm : ∀ s : Binary, s.weights = t.weights → t.score ≤ s.score) : t.Comb := by
  by_contra hc
  obtain ⟨s, he, hi⟩ := exists_cost_improvement t hc
  cases t with
  | leaf => exact hc trivial
  | fork l r =>
    have hn := numerator_eq_of_weights he
    have hs := hm s he
    unfold score at hs
    rw [hn] at hs
    exact (not_lt_of_ge hs) (div_lt_div_of_pos_left (fork_num_pos l r) (fork_cost_pos l r) hi)

/-- Path from the root to an existing vertex, including the empty path to the root. -/
inductive Position : Binary → Type where
  | here {t} : Position t
  | left {l r} : Position l → Position (.fork l r)
  | right {l r} : Position r → Position (.fork l r)

namespace Position

def depth {t : Binary} : Position t → ℕ
  | .here => 0
  | .left p => p.depth + 1
  | .right p => p.depth + 1

def subtree {t : Binary} : Position t → Binary
  | .here => t
  | .left p => p.subtree
  | .right p => p.subtree

def insert {t : Binary} (w : Weight) : Position t → Binary
  | .here => .fork t (.leaf w)
  | @left _ r p => .fork (p.insert w) r
  | @right l _ p => .fork l (p.insert w)

theorem insert_mass {t : Binary} (p : Position t) (w : Weight) :
    (p.insert w).mass = t.mass + w.val := by
  induction p with
  | here => rfl
  | left p ih => simp only [insert, mass, ih]; ring
  | right p ih => simp only [insert, mass, ih]; ring

/-- Exact increase from adding a new leaf, also when insertion creates a new root. -/
theorem insert_cost {t : Binary} (p : Position t) (w : Weight) :
    (p.insert w).cost = t.cost + p.subtree.mass + w.val * (p.depth + 1 : ℝ) := by
  induction p with
  | here => simp [insert, cost, mass, subtree, depth, add_assoc]
  | left p ih => simp only [insert, cost, subtree, depth, Nat.cast_add, Nat.cast_one, ih, insert_mass]; ring
  | right p ih => simp only [insert, cost, subtree, depth, Nat.cast_add, Nat.cast_one, ih, insert_mass]; ring

end Position
end Binary

/-- A finite tree allowing arbitrary degree (including zero and one) and a self-weight at
every vertex. The numerator at positive outdegree uses strict descendant mass. Lean's
real division convention yields 0 at a unary branch, as required by the index. -/
inductive CloneTree where
  | node (weight : ℝ) (arity : ℕ) (children : Fin arity → CloneTree)

namespace CloneTree

def mass : CloneTree → ℝ
  | .node w _ c => w + ∑ i, (c i).mass

def weightedDepth (d : ℕ) : CloneTree → ℝ
  | .node w _ c => d * w + ∑ i, weightedDepth (d+1) (c i)

def den : CloneTree → ℝ
  | .node _ _ c => (∑ i, (c i).mass) + ∑ i, (c i).den

def h (x : ℝ) := x * Real.log x

def num : CloneTree → ℝ
  | .node _ n c =>
    (h (∑ i, (c i).mass) - ∑ i, h (c i).mass) / Real.log n + ∑ i, (c i).num

def score (t : CloneTree) := t.num / t.den

theorem score_root_independent (a b : ℝ) (n : ℕ) (c : Fin n → CloneTree) :
    (node a n c).score = (node b n c).score := rfl

theorem weightedDepth_eq (t : CloneTree) (d : ℕ) :
    t.weightedDepth d = t.den + d*t.mass := by
  induction t generalizing d with
  | node w n c ih =>
    simp only [weightedDepth, den, mass, ih, Nat.cast_add, Nat.cast_one,
      Finset.sum_add_distrib, add_mul, one_mul, ← Finset.mul_sum, mul_add]
    ring

theorem den_eq_weightedDepth (t : CloneTree) : t.den = t.weightedDepth 0 := by
  simp [weightedDepth_eq]

end CloneTree

/- Fractional objectives with additive, independently selectable local contributions. -/
namespace LocalResolution

variable {I : Type*} [Fintype I] {P : I → Type*}
variable (a b : ∀ i, P i → ℝ)

def totalScore (x : ∀ i, P i) := (∑ i, a i (x i)) / ∑ i, b i (x i)

def residual (r : ℝ) (i : I) (p : P i) := a i p - r*b i p

theorem sum_residual (x : ∀ i, P i) (r : ℝ) :
    (∑ i, residual a b r i (x i)) = (∑ i, a i (x i)) - r * ∑ i, b i (x i) := by
  simp [residual, Finset.sum_sub_distrib, Finset.mul_sum]

/-- A product choice is a global minimizer if and only if each coordinate minimizes
its local affine cost at the very same global score. -/
theorem min_iff_local (x : ∀ i, P i)
    (hb : ∀ y : ∀ i, P i, 0 < ∑ i, b i (y i)) :
    (∀ y, totalScore a b x ≤ totalScore a b y) ↔
      ∀ i p, residual a b (totalScore a b x) i (x i) ≤
        residual a b (totalScore a b x) i p := by
  classical
  let r := totalScore a b x
  have hx : (∑ i, residual a b r i (x i)) = 0 := by
    rw [sum_residual]; dsimp [r, totalScore]
    field_simp [(hb x).ne']
  have nonneg (y : ∀ i, P i) :
      r ≤ totalScore a b y ↔ 0 ≤ ∑ i, residual a b r i (y i) := by
    rw [sum_residual, sub_nonneg, totalScore, le_div_iff₀ (hb y)]
  constructor
  · intro h i p
    let y := Function.update x i p
    have hy := (nonneg y).mp (h y)
    have hs : (∑ j ∈ (Finset.univ.erase i), residual a b r j (y j)) =
        ∑ j ∈ (Finset.univ.erase i), residual a b r j (x j) := by
      apply Finset.sum_congr rfl
      intro j hj
      simp [y, Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), hs] at hy
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at hx
    simp only [y, Function.update_self] at hy
    change residual a b r i (x i) ≤ residual a b r i p
    linarith
  · intro h y
    apply (nonneg y).mpr
    rw [← hx]
    exact Finset.sum_le_sum fun i _ => h i (y i)

theorem max_iff_local (x : ∀ i, P i)
    (hb : ∀ y : ∀ i, P i, 0 < ∑ i, b i (y i)) :
    (∀ y, totalScore a b y ≤ totalScore a b x) ↔
      ∀ i p, residual a b (totalScore a b x) i p ≤
        residual a b (totalScore a b x) i (x i) := by
  have H := min_iff_local (fun i p => -(a i p)) b x hb
  have hs (y : ∀ i, P i) :
      totalScore (fun i p => -(a i p)) b y = -totalScore a b y := by
    simp [totalScore, neg_div]
  have hr (i : I) (p : P i) :
      residual (fun j q => -(a j q)) b (-totalScore a b x) i p =
        -residual a b (totalScore a b x) i p := by unfold residual; ring
  simpa only [hs, hr, neg_le_neg_iff] using H

/-- Score and exact width for independent equal-mass trifurcations. Here t is the
sum of 2a over resolved trifurcations, and ρ is their common incremental slope. -/
def resolved (A B ρ t : ℝ) := (A + ρ*t)/(B+t)

theorem resolved_diff (A ρ : ℝ) {B t : ℝ} (hB : 0 < B) (ht : 0 ≤ t) :
    resolved A B ρ t - resolved A B ρ 0 = t/(B+t)*(ρ-A/B) := by
  simp only [resolved, mul_zero, add_zero]
  field_simp [hB.ne', (add_pos_of_pos_of_nonneg hB ht).ne']; ring

theorem width (A ρ : ℝ) {B T : ℝ} (hB : 0 < B) (hT : 0 ≤ T) :
    |resolved A B ρ T - resolved A B ρ 0| = T/(B+T)*|ρ-A/B| := by
  rw [resolved_diff A ρ hB hT, abs_mul, abs_of_nonneg (div_nonneg hT (by linarith))]

theorem equal_endpoints_iff (A ρ : ℝ) {B T : ℝ} (hB : 0 < B) (hT : 0 ≤ T) :
    resolved A B ρ T = resolved A B ρ 0 ↔ T = 0 ∨ ρ = A/B := by
  rw [← sub_eq_zero, resolved_diff A ρ hB hT, mul_eq_zero, div_eq_zero_iff, sub_eq_zero]
  simp [(add_pos_of_pos_of_nonneg hB hT).ne']

theorem resolved_step (A ρ : ℝ) {B s t : ℝ} (hB : 0 < B) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    resolved A B ρ t - resolved A B ρ s =
      (t-s) * (ρ*B-A) / ((B+s)*(B+t)) := by
  unfold resolved
  field_simp [(add_pos_of_pos_of_nonneg hB hs).ne', (add_pos_of_pos_of_nonneg hB ht).ne']
  ring

/-- Every intermediate resolution lies between the two attained endpoints.
Together with width this gives the actual span, even for discrete reachable t. -/
theorem resolved_between (A ρ : ℝ) {B T t : ℝ} (hB : 0 < B) (ht : 0 ≤ t) (hle : t ≤ T) :
    min (resolved A B ρ 0) (resolved A B ρ T) ≤ resolved A B ρ t ∧
    resolved A B ρ t ≤ max (resolved A B ρ 0) (resolved A B ρ T) := by
  have hT := ht.trans hle
  have h0 := resolved_step A ρ hB (s:=0) le_rfl ht
  have h1 := resolved_step A ρ hB ht hT
  by_cases h : 0 ≤ ρ*B-A
  · have l : resolved A B ρ 0 ≤ resolved A B ρ t := by
      apply sub_nonneg.mp; rw [h0, sub_zero]
      exact div_nonneg (mul_nonneg ht h) (by positivity)
    have u : resolved A B ρ t ≤ resolved A B ρ T := by
      apply sub_nonneg.mp; rw [h1]
      exact div_nonneg (mul_nonneg (sub_nonneg.mpr hle) h) (by positivity)
    exact ⟨(min_le_left _ _).trans l, u.trans (le_max_right _ _)⟩
  · have l : resolved A B ρ T ≤ resolved A B ρ t := by
      apply sub_nonpos.mp; rw [h1]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hle) (le_of_not_ge h)) (by positivity)
    have u : resolved A B ρ t ≤ resolved A B ρ 0 := by
      apply sub_nonpos.mp; rw [h0]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by linarith) (le_of_not_ge h)) (by positivity)
    exact ⟨(min_le_right _ _).trans l, u.trans (le_max_left _ _)⟩

end LocalResolution

namespace ThreeLeaf

/-- For three leaves the root is either ternary or has one shallow leaf of
mass fraction p; the entropy H is common to all four candidate formulas. -/
def log₂3 : ℝ := Real.log 3 / Real.log 2
def star (H : ℝ) := H / log₂3
def binary (H p : ℝ) := H / (2-p)

theorem log₂3_bounds : 0 < log₂3 ∧ log₂3 < 5/3 := by
  have h := Real.log_lt_log (by norm_num : (0:ℝ) < 3^3) (by norm_num : (3:ℝ)^3 < 2^5)
  rw [Real.log_pow, Real.log_pow] at h
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · exact div_pos (Real.log_pos (by norm_num)) h2
  · apply (div_lt_iff₀ h2).mpr
    norm_num at h
    linarith

theorem shallow_mono {H p q : ℝ} (hH : 0 < H) (hpq : p ≤ q) (hq : q < 2) :
    binary H p ≤ binary H q :=
  div_le_div_of_nonneg_left hH.le (by linarith) (by linarith)

theorem lightest_beats_star {H p : ℝ} (hH : 0 < H) (hp : p ≤ 1/3) :
    binary H p < star H := by
  exact div_lt_div_of_pos_left hH log₂3_bounds.1 (by linarith [log₂3_bounds.2])

theorem heaviest_crossing {H p : ℝ} (hH : 0 < H) (hp : p < 2) :
    (star H < binary H p ↔ 2-log₂3 < p) ∧
    (star H = binary H p ↔ p = 2-log₂3) ∧
    (binary H p < star H ↔ p < 2-log₂3) := by
  have hden : 0 < 2-p := by linarith
  have hlog := log₂3_bounds.1
  unfold star binary
  rw [div_lt_div_iff₀ hlog hden, div_lt_div_iff₀ hden hlog, div_eq_div_iff hlog.ne' hden.ne',
    mul_lt_mul_left hH, mul_lt_mul_left hH]
  constructor
  · constructor <;> intro h <;> linarith
  · constructor <;> constructor <;> intro h
    · have he := mul_left_cancel₀ hH.ne' h
      linarith
    · congr 1; linarith
    · linarith
    · linarith

end ThreeLeaf
end ExtensionExtrema
