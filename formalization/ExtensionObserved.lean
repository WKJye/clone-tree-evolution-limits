import ExtensionCloneEntropy
import ExtensionInferenceCalibration

/-! Deterministic parts of E06-6–9, with population masses at internal nodes.
All branches represented here have survived the pruning of empty subtrees. -/
noncomputable section
open Finset Real

namespace ExtensionExtrema.CloneTree

/-- Total strict-descendant mass at unary vertices. -/
def unaryWeight : CloneTree → ℝ
  | .node _ n c => (if n = 1 then ∑ i, (c i).mass else 0) + ∑ i, unaryWeight (c i)

/-- Equal-length numerator using the Noble–Verity value one at a single branch. -/
def nodeEvenness : CloneTree → ℝ
  | .node _ n c => (if n = 1 then ∑ i, (c i).mass else localRaw c / log n) +
      ∑ i, nodeEvenness (c i)

theorem evenness_num (t : CloneTree) : t.nodeEvenness = t.num + t.unaryWeight := by
  induction t with
  | node w n c ih =>
    simp only [nodeEvenness, num, unaryWeight, ih, sum_add_distrib, localRaw]
    by_cases hn : n = 1 <;> simp [hn] <;> ring

/-- Exact unary discrepancy for a tree with nonzero comparison weight.
The original convention for an isolated vertex is treated separately. -/
theorem evenness_gap (t : CloneTree) (_ht : t.den ≠ 0) :
    t.nodeEvenness/t.den - t.score = t.unaryWeight/t.den := by
  rw [evenness_num, score, add_div]; ring

/-- Mass lost from the unnormalized entropy telescoping sum at occupied nodes. -/
def selfDefect : CloneTree → ℝ
  | .node w _ c => (h (w + ∑ i, (c i).mass) - h (∑ i, (c i).mass)) +
      ∑ i, selfDefect (c i)

theorem total_entropy_identity (t : CloneTree) : t.treeRaw + t.selfDefect = h t.mass := by
  induction t with
  | node w n c ih =>
    have hh : (∑ i, ((c i).treeRaw + (c i).selfDefect)) = ∑ i, h (c i).mass :=
      sum_congr rfl (fun i _ => ih i)
    rw [sum_add_distrib] at hh
    simp only [treeRaw, selfDefect, mass, localRaw]
    linarith

end ExtensionExtrema.CloneTree

namespace Research.Observed

/-- Multiplying all births by t and dividing all deaths by t preserves the
holding rate of a type exactly in these two cases. -/
theorem equal_clock_iff {b d t : ℝ} (ht : t ≠ 0) :
    t*b+d/t = b+d ↔ t=1 ∨ t*b=d := by
  constructor
  · intro h
    have hh : (t-1)*(t*b-d)=0 := by field_simp at h; nlinarith
    rcases mul_eq_zero.mp hh with h1|h2
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (rfl|h)
    · simp
    · rw [← h]; field_simp; ring

/-- A common birth multiplier either fixes every rate, or interchanges births
and deaths with a common death/birth ratio at every type. -/
theorem all_clocks_iff {ι : Type*} (b d : ι → ℝ) {t : ℝ} (ht : t ≠ 0) :
    (∀ i, t*b i+d i/t=b i+d i) ↔ t=1 ∨ ∀ i, d i=t*b i := by
  simp_rw [equal_clock_iff ht]
  by_cases h : t=1 <;> simp [h,eq_comm]

/-- For a mixed-type two-event cycle, the rate ratios at each end agree. -/
theorem mixed_cycle_ratio {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y) (ha : 0 < a) (hb : 0 < b)
    (hh : y^2 = x*((a*x+b*y)/(a+b))) : x=y := by
  have hs : a+b ≠ 0 := by positivity
  field_simp [hs] at hh
  have eq : (y-x)*(a*(x+y)+b*y)=0 := by nlinarith
  have hp : 0 < a*(x+y)+b*y := by positivity
  exact (sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right hp.ne')).symm

/-- On a finite observation alphabet, a likelihood-ratio threshold (including
randomization on ties) gives the greatest power among tests of its size. -/
theorem optimal_test {ι : Type*} (s : Finset ι) (p q test alt : ι → ℝ) {cut : ℝ}
    (hc : 0 ≤ cut) (h0 : ∀ i ∈ s, 0 ≤ alt i) (h1 : ∀ i ∈ s, alt i ≤ 1)
    (hi : ∀ i ∈ s, cut*p i < q i → test i = 1)
    (lo : ∀ i ∈ s, q i < cut*p i → test i = 0)
    (level : ∑ i ∈ s, p i * alt i ≤ ∑ i ∈ s, p i * test i) :
    ∑ i ∈ s, q i * alt i ≤ ∑ i ∈ s, q i * test i := by
  have localBound (i) (hm : i ∈ s) :
      q i*alt i - cut*(p i*alt i) ≤ q i*test i - cut*(p i*test i) := by
    rcases lt_trichotomy (cut*p i) (q i) with h|h|h
    · rw [hi i hm h]; nlinarith [mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr (h1 i hm))]
    · rw [← h]; ring_nf; rfl
    · rw [lo i hm h]; nlinarith [mul_nonneg (sub_nonneg.mpr h.le) (h0 i hm)]
  have hs := Finset.sum_le_sum localBound
  simp only [sum_sub_distrib, ← mul_sum] at hs
  linarith [mul_le_mul_of_nonneg_left level hc]

section Information
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def observedMass (w : ι → κ → ℝ) (j : κ) := ∑ i, w i j

/-- Conditional mean of the full-data score after recording outcome j. -/
def observedScore (w : ι → κ → ℝ) (score : ι → ℝ) (j : κ) :=
  (∑ i, w i j*score i)/observedMass w j

omit [Fintype κ] in
private theorem weighted_mean (w : ι → κ → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (s : ι → ℝ) (j : κ) : observedMass w j*observedScore w s j = ∑ i, w i j*s i := by
  by_cases hz : observedMass w j = 0
  · have hzero (i : ι) : w i j = 0 := by
      apply le_antisymm _ (hw i j)
      exact (single_le_sum (fun k _ => hw k j) (mem_univ i)).trans hz.le
    simp [hz,hzero]
  · unfold observedScore; field_simp

/-- The finite observation kernel loses exactly the mean conditional variance
of the full-data score, including observations of probability zero. -/
theorem information_identity (w : ι → κ → ℝ) (hw : ∀ i j, 0 ≤ w i j) (s : ι → ℝ) :
    (∑ j, ∑ i, w i j*(s i)^2) =
    (∑ j, observedMass w j*(observedScore w s j)^2) +
      ∑ j, ∑ i, w i j*(s i-observedScore w s j)^2 := by
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  let a := observedScore w s j
  have term (i : ι) : w i j*(s i-a)^2 = w i j*(s i)^2-
      (w i j*s i)*(2*a)+w i j*a^2 := by ring
  change (∑ i, w i j*(s i)^2) = observedMass w j*a^2+∑ i, w i j*(s i-a)^2
  simp_rw [term]
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul]
  have hm : observedMass w j*a = ∑ i, w i j*s i := weighted_mean w hw s j
  rw [← hm]
  unfold observedMass; ring

theorem information_le (w : ι → κ → ℝ) (hw : ∀ i j, 0 ≤ w i j) (s : ι → ℝ) :
    (∑ j, observedMass w j*(observedScore w s j)^2) ≤ ∑ j, ∑ i, w i j*(s i)^2 := by
  rw [information_identity w hw s]
  exact le_add_of_nonneg_right (sum_nonneg fun j _ => sum_nonneg fun i _ =>
    mul_nonneg (hw i j) (sq_nonneg _))

theorem information_eq_iff (w : ι → κ → ℝ) (hw : ∀ i j, 0 ≤ w i j) (s : ι → ℝ) :
    (∑ j, ∑ i, w i j*(s i)^2) = (∑ j, observedMass w j*(observedScore w s j)^2) ↔
    ∀ i j, 0 < w i j → s i = observedScore w s j := by
  rw [information_identity w hw s, add_eq_left]
  have hn (i : ι) (j : κ) : 0 ≤ w i j*(s i-observedScore w s j)^2 :=
    mul_nonneg (hw i j) (sq_nonneg _)
  constructor
  · intro h i j hp
    have hh := (sum_eq_zero_iff_of_nonneg (fun k _ => sum_nonneg fun a _ => hn a k)).mp h j (mem_univ _)
    have hz := (sum_eq_zero_iff_of_nonneg (fun a _ => hn a j)).mp hh i (mem_univ _)
    have he := (mul_eq_zero.mp hz).resolve_left hp.ne'
    nlinarith
  · intro h
    apply sum_eq_zero
    intro j _
    apply sum_eq_zero
    intro i _
    by_cases hp : 0 < w i j
    · simp [h i j hp]
    · simp [le_antisymm (le_of_not_gt hp) (hw i j)]
end Information

end Research.Observed
