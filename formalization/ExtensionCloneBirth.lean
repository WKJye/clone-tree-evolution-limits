import ExtensionCloneEntropy
import ExtensionEvolution

/-! Pure-birth zero atom. Every clone stores its population and descendants. The indicator of a
positive score stays one after the first fork because pure birth preserves all
existing branches. -/

namespace Research.Evolution
noncomputable section
open ExtensionExtrema
open Finset

/-- Each count is one less than its clone's population. -/
inductive Shape where
  | tip (extra : ℕ)
  | unary (extra : ℕ) (child : Shape)
  | split (extra degree : ℕ) (children : Fin (degree+2) → Shape)

namespace Shape

def cells : Shape → ℕ
  | tip m => m+1
  | unary m c => (m+1)+c.cells
  | split m _ c => (m+1)+∑ i, (c i).cells

def good : Shape → ℕ
  | tip m => m+1
  | unary _ c => c.good
  | split .. => 0

def tree : Shape → CloneTree
  | tip m => .node (m+1) 0 Fin.elim0
  | unary m c => .node (m+1) 1 (fun _ => c.tree)
  | split m k c => .node (m+1) (k+2) (fun i => (c i).tree)

theorem occupied (t : Shape) : t.tree.occupied := by
  induction t with
  | tip => simp [tree, CloneTree.occupied]
  | unary _ _ ih => simp [tree, CloneTree.occupied, ih]
  | split _ _ _ ih => simp [tree, CloneTree.occupied, ih]

theorem score_zero (t : Shape) : t.tree.score = 0 ↔ t.good ≠ 0 := by
  rw [CloneTree.zero_score_iff_line t.occupied]
  induction t with
  | tip => simp [tree, good, CloneTree.singleLine]
  | unary _ _ ih => simpa [tree, good, CloneTree.singleLine] using ih
  | split => simp [tree, good, CloneTree.singleLine]

/-- Sum a terminal payoff over every possible parent cell. Equal resulting
clonal trees occur with multiplicity, one for each eligible parent. -/
def parentSum : Shape → Bool → (Shape → ℝ) → ℝ
  | tip m, b, f => (m+1) * f (if b then unary m (tip 0) else tip (m+1))
  | unary m c, b, f =>
    (m+1)*f (if b then split m 0 ![c, tip 0] else unary (m+1) c) +
      c.parentSum b (fun u => f (unary m u))
  | split m k c, b, f =>
    (m+1)*f (if b then split m (k+1) (Fin.lastCases (tip 0) c) else split (m+1) k c) +
      ∑ j, (c j).parentSum b (fun u => f (split m k (Function.update c j u)))

theorem parent_const (t : Shape) (b : Bool) (v : ℝ) :
    t.parentSum b (fun _ => v) = t.cells * v := by
  induction t with
  | tip => simp [cells, parentSum]
  | unary _ _ ih => simp [cells, parentSum, ih, add_mul]
  | split _ _ _ ih => simp [cells, parentSum, ih, add_mul, Finset.sum_mul]

/-- Exact split of the parent population according to whether a new mark
extends the unique lineage. Covers trees already containing forks as well. -/
theorem parent_good (t : Shape) (b : Bool) (f : ℕ → ℝ) :
    t.parentSum b (fun u => f u.good) =
      if b then t.good * f 1 + ((t.cells:ℝ) - t.good)*f 0
      else t.good * f (t.good+1) + ((t.cells:ℝ) - t.good)*f t.good := by
  induction t with
  | tip m => cases b <;> simp [parentSum, cells, good]
  | unary m c ih =>
    cases b <;> simp [parentSum, good, cells, ih] <;> ring
  | split m k c ih =>
    cases b <;> simp [parentSum, good, cells, parent_const, Finset.sum_mul, add_mul]

theorem cells_pos (t : Shape) : 0 < t.cells := by cases t <;> simp [cells]

theorem pure_birth_projection (t : Shape) (p : ℝ) (f : ℕ → ℝ) :
    ((1-p)*t.parentSum false (fun s => f s.good) +
      p*t.parentSum true (fun s => f s.good)) / t.cells =
      birth p t.cells t.good f := by
  simp only [parent_good, Bool.false_eq_true, ↓reduceIte, birth]
  have hn : (t.cells : ℝ) ≠ 0 := by exact_mod_cast t.cells_pos.ne'
  field_simp

/-- All outcomes from one birth have exactly one additional cell. This
allows equality of payoffs to be required only on the reachable population. -/
theorem parent_congr (t : Shape) (b : Bool) (f h : Shape → ℝ)
    (eqv : ∀ u, u.cells = t.cells+1 → f u = h u) :
    t.parentSum b f = t.parentSum b h := by
  induction t generalizing f h with
  | tip m =>
    simp only [parentSum]
    congr 1
    apply eqv
    cases b <;> simp [cells]
  | unary m c ih =>
    simp only [parentSum]
    congr 1
    · congr 1
      apply eqv
      cases b <;> simp [cells, Fin.sum_univ_two] <;> omega
    · apply ih; intro u hu
      apply eqv
      simp only [cells, hu]; omega
  | split m k c ih =>
    simp only [parentSum]
    congr 1
    · congr 1
      apply eqv
      cases b
      · simp [cells]; omega
      · simp only [↓reduceIte, cells]
        rw [Fin.sum_univ_castSucc]
        simp [cells, Nat.add_assoc]
    · apply sum_congr rfl
      intro j _
      apply ih j; intro u hu
      apply eqv
      simp only [cells]
      have hsame (i) (hi : i ∈ univ.erase j) :
          (Function.update c j u i).cells = (c i).cells := by
        rw [Function.update_of_ne (mem_erase.mp hi).1]
      rw [← add_sum_erase univ _ (mem_univ j), ← add_sum_erase univ (fun i => (c i).cells) (mem_univ j)]
      rw [Function.update_self, sum_congr rfl hsame, hu]
      omega

def nextMean (p : ℝ) (t : Shape) (f : Shape → ℝ) : ℝ :=
  ((1-p)*t.parentSum false f + p*t.parentSum true f)/t.cells

def treeMean (p : ℝ) : ℕ → (Shape → ℝ) → ℝ
  | 0, f => f (tip 0)
  | n+1, f => treeMean p n (fun t => nextMean p t f)

theorem treeMean_congr (p : ℝ) (n : ℕ) (f h : Shape → ℝ)
    (eqv : ∀ u, u.cells = n+1 → f u = h u) : treeMean p n f = treeMean p n h := by
  induction n generalizing f h with
  | zero => exact eqv (tip 0) rfl
  | succ n ih =>
    apply ih
    intro t ht
    have hg (u : Shape) (hu : u.cells = t.cells+1) : f u = h u := eqv u (by omega)
    simp only [nextMean, parent_congr t false f h hg, parent_congr t true f h hg]

theorem lump_full_tree (p : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    treeMean p n (fun t => f t.good) = mean p n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [treeMean, mean]
    rw [← ih]
    apply treeMean_congr
    intro t ht
    simpa [nextMean, ht] using t.pure_birth_projection p f

/-- After n births the clonal tree is scored from its own node entropies.
This proves the zero atom from the full uniform-parent birth process without
assuming a law for the tree shape or for the number of eligible cells. -/
theorem full_tree_zero_atom (p : ℝ) (n : ℕ) :
    treeMean p n (fun t => if t.tree.score = 0 then 1 else 0) = (zeroRec p n).1 := by
  have h (t : Shape) : (if t.tree.score = 0 then (1:ℝ) else 0) = onLine t.good := by
    by_cases hz : t.good = 0 <;> simp [t.score_zero, hz, onLine]
  simp_rw [h, lump_full_tree, (line_law p n).1]


def founderOnly : Shape → ℝ
  | tip _ => 1
  | _ => 0

theorem founder_transition (p : ℝ) (t : Shape) :
    nextMean p t founderOnly = (1-p)*founderOnly t := by
  cases t with
  | tip m =>
    simp [nextMean, cells, parentSum, founderOnly]
    field_simp
  | unary m c => simp [nextMean, parentSum, founderOnly, parent_const]
  | split m k c => simp [nextMean, parentSum, founderOnly, parent_const]

theorem parent_smul (t : Shape) (b : Bool) (a : ℝ) (f : Shape → ℝ) :
    t.parentSum b (fun u => a*f u) = a*t.parentSum b f := by
  induction t generalizing f with
  | tip => simp [parentSum]; ring
  | unary m c ih =>
    simp only [parentSum]
    rw [ih (fun u => f (unary m u))]
    ring
  | split m k c ih =>
    simp only [parentSum]
    have hterm (j : Fin (k+2)) := ih j (fun u => f (split m k (Function.update c j u)))
    simp_rw [hterm, ← mul_sum]
    ring

theorem treeMean_smul (p a : ℝ) (n : ℕ) (f : Shape → ℝ) :
    treeMean p n (fun t => a*f t) = a*treeMean p n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [treeMean]
    rw [← ih]
    congr 1
    funext t
    simp only [nextMean, parent_smul]
    ring

theorem no_mark_probability (p : ℝ) (n : ℕ) :
    treeMean p n founderOnly = (1-p)^n := by
  induction n with
  | zero => simp [treeMean, founderOnly]
  | succ n ih => simp only [treeMean, founder_transition, treeMean_smul, ih, pow_succ]; ring

/-- If every birth is a mutation, the probability of score zero after n births
is exactly 1/n!, including the founder-only convention at n=0. -/
theorem full_mark_zero (n : ℕ) :
    treeMean 1 n (fun t => if t.tree.score = 0 then 1 else 0) = 1 / (n.factorial : ℝ) :=
  (full_tree_zero_atom 1 n).trans (all_marked n).1


/-- Two scalar induction bounds give a uniform, exponentially decreasing upper
bound on the event that all mutations have stayed on a single lineage. -/
theorem zero_bounds {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (n : ℕ) :
    0 ≤ (zeroRec p n).1 ∧ (zeroRec p n).1 ≤ 2*(1-p/2)^n ∧
    0 ≤ (zeroRec p n).2 ∧ (zeroRec p n).2 ≤ (1-p/2)^n := by
  induction n with
  | zero => norm_num [zeroRec]
  | succ n ih =>
    obtain ⟨hz, hz', hw, hw'⟩ := ih
    have hq : 0 ≤ 1-p := by linarith
    have hr : 0 ≤ 1-p/2 := by linarith
    have hn : 0 < (n : ℝ) + 2 := by positivity
    have hf : 0 ≤ (1-p) + p/(n+2 : ℝ) := by positivity
    have hsmall : p/((n:ℝ)+2) ≤ p/2 := by
      exact div_le_div_of_nonneg_left hp (by norm_num) (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
    simp only [zeroRec, pow_succ]
    refine ⟨by positivity, ?_, by positivity, ?_⟩
    · nlinarith [mul_le_mul_of_nonneg_left hz' hq, mul_le_mul_of_nonneg_left hw' hp]
    · rw [mul_comm ((1-p/2)^n)]
      exact mul_le_mul (by linarith) hw' hw hr

theorem zero_atom_tends_to_zero {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) :
    Filter.Tendsto (fun n => treeMean p n (fun t => if t.tree.score = 0 then 1 else 0))
      Filter.atTop (nhds 0) := by
  simp_rw [full_tree_zero_atom]
  apply squeeze_zero (fun n => (zero_bounds hp.le hp' n).1)
    (fun n => (zero_bounds hp.le hp' n).2.1)
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : 0 ≤ 1-p/2)
    (by linarith : 1-p/2 < 1)).const_mul 2


end Shape
end
end Research.Evolution
