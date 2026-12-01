import ExtensionMatching
import Mathlib.Probability.Distributions.Poisson
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! The rare-mutation limiting object, independently of its approximation by
the growing process: a Poisson number of iid positive, discrete clone sizes. -/
namespace Research.RareStars
open scoped ENNReal NNReal
open ProbabilityTheory ExtensionExtrema CloneTree
noncomputable section

def star {k : ℕ} (sizes : Fin k → ℕ) : CloneTree :=
  .node 1 k (fun i => .node ((sizes i : ℝ)+1) 0 Fin.elim0)

theorem occupied_star {k : ℕ} (f : Fin k → ℕ) : (star f).occupied := by
  simp [star, occupied]

theorem star_zero_iff {k : ℕ} (f : Fin k → ℕ) : (star f).score = 0 ↔ k ≤ 1 := by
  rw [zero_score_iff_line (occupied_star f)]
  simp [star, singleLine]

theorem star_unit {k : ℕ} (hk : 2 ≤ k) (u : ℕ) : (star (fun _ : Fin k => u)).score = 1 := by
  apply (Research.Matching.full_score_iff (by omega) (occupied_star _)).2
  simp [star, Research.Matching.Perfect, show k ≠ 1 by omega]

def draws (μ : PMF ℕ) : (k : ℕ) → PMF (Fin k → ℕ)
  | 0 => PMF.pure Fin.elim0
  | k+1 => μ.bind (fun x => (draws μ k).map (Fin.cons x))

theorem same_marks (μ : PMF ℕ) (u : ℕ) (hu : u ∈ μ.support) (k : ℕ) :
    (fun _ : Fin k => u) ∈ (draws μ k).support := by
  induction k with
  | zero =>
    apply (PMF.mem_support_pure_iff _ _).2
    funext i; exact Fin.elim0 i
  | succ k ih =>
    apply (PMF.mem_support_bind_iff _ _ _).2
    refine ⟨u,hu,(PMF.mem_support_map_iff _ _ _).2 ⟨_,ih,?_⟩⟩
    funext i; refine Fin.cases rfl (fun _ => rfl) i

def scores (r : ℝ≥0) (μ : PMF ℕ) : PMF ℝ :=
  (poissonPMF r).bind (fun k => (draws μ k).map (fun f => (star f).score))

private theorem at_zero (μ : PMF ℕ) (k : ℕ) :
    ((draws μ k).map (fun f => (star f).score)) 0 = if k ≤ 1 then 1 else 0 := by
  classical
  rw [PMF.map_apply]
  simp only [eq_comm (a := (0:ℝ)),star_zero_iff]
  by_cases hk : k ≤ 1 <;> simp [hk]

/-- Exact zero atom of the countable marked-star distribution, for any
single-branch size distribution and including intensity zero. -/
theorem zero_atom (r : ℝ≥0) (μ : PMF ℕ) :
    scores r μ 0 = ENNReal.ofReal (Real.exp (-r)*(1+r)) := by
  classical
  rw [scores,PMF.bind_apply]
  simp_rw [at_zero]
  rw [tsum_eq_sum (s := Finset.range 2) (fun n hn => by
    have hn' : ¬ n ≤ 1 := by simp only [Finset.mem_range] at hn; omega
    simp [hn'])]
  simp [Finset.sum_range_succ,poissonPMF,poissonPMFReal, mul_add,
    ENNReal.ofReal_add (Real.exp_nonneg _) (mul_nonneg (Real.exp_nonneg _) r.coe_nonneg)]
  change ENNReal.ofReal (poissonPMFReal r 0) + ENNReal.ofReal (poissonPMFReal r 1) = _
  norm_num [poissonPMFReal]

theorem one_in_support {r : ℝ≥0} (hr : 0 < r) (μ : PMF ℕ) :
    (1:ℝ) ∈ (scores r μ).support := by
  obtain ⟨u,hu⟩ := μ.support_nonempty
  apply (PMF.mem_support_bind_iff _ _ _).2
  refine ⟨2, ?_, (PMF.mem_support_map_iff _ _ _).2 ⟨_, same_marks μ u hu 2, star_unit (by decide) u⟩⟩
  exact ENNReal.ofReal_ne_zero_iff.mpr (poissonPMFReal_pos hr)

theorem zero_in_support (r : ℝ≥0) (μ : PMF ℕ) : (0:ℝ) ∈ (scores r μ).support := by
  rw [PMF.mem_support_iff, zero_atom, ENNReal.ofReal_ne_zero_iff]; positivity

/-- About any center, the squared loss is positive. No moment or
nondegeneracy hypothesis on the positive integer branch sizes is required. -/
theorem positive_spread {r : ℝ≥0} (hr : 0 < r) (μ : PMF ℕ) (c : ℝ) :
    0 < ∑' x : ℝ, scores r μ x * ENNReal.ofReal ((x-c)^2) := by
  obtain ⟨x,hx,hn⟩ : ∃ x : ℝ, x ∈ (scores r μ).support ∧ x ≠ c := by
    by_cases hc : c=0
    · exact ⟨1,one_in_support hr μ, by simp [hc]⟩
    · exact ⟨0,zero_in_support r μ,Ne.symm hc⟩
  have hp : 0 < scores r μ x := pos_iff_ne_zero.mpr hx
  have hs : 0 < ENNReal.ofReal ((x-c)^2) := ENNReal.ofReal_pos.mpr (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))
  exact (ENNReal.mul_pos hp.ne' hs.ne').trans_le (ENNReal.le_tsum x)

theorem in_unit_interval (r : ℝ≥0) (μ : PMF ℕ) {x : ℝ} (hx : x ∈ (scores r μ).support) :
    0 ≤ x ∧ x ≤ 1 := by
  obtain ⟨k,_,h⟩ := (PMF.mem_support_bind_iff _ _ _).mp hx
  obtain ⟨f,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  have ho := occupied_star f
  have hd := den_nonnegative ho
  unfold score
  exact ⟨div_nonneg (num_nonneg_occupied ho) hd,
    div_le_one_of_le₀ (Research.Matching.deficit_criterion ho).1 hd⟩

/-- Every real center has finite, strictly positive mean squared deviation.
In particular choose the mean of the score distribution for the variance. -/
theorem positive_variance_about {r : ℝ≥0} (hr : 0 < r) (μ : PMF ℕ) (c : ℝ) :
    0 < (∑' x : ℝ, scores r μ x * ENNReal.ofReal ((x-c)^2)).toReal := by
  have hb (x : ℝ) : scores r μ x * ENNReal.ofReal ((x-c)^2) ≤
      scores r μ x * ENNReal.ofReal ((1+|c|)^2) := by
    by_cases hx : x ∈ (scores r μ).support
    · obtain ⟨h0,h1⟩ := in_unit_interval r μ hx
      apply mul_le_mul_left' _ _
      apply ENNReal.ofReal_le_ofReal
      have h := abs_sub x c
      rw [abs_of_nonneg h0] at h
      have hab : |x-c| ≤ 1+|c| := by linarith
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (x-c)) hab 2
    · have hz : scores r μ x = 0 := not_ne_iff.mp hx
      simp [hz]
  have bound := ENNReal.tsum_le_tsum hb
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul] at bound
  exact ENNReal.toReal_pos (positive_spread hr μ c).ne' (lt_of_le_of_lt bound ENNReal.ofReal_lt_top).ne

end
end Research.RareStars
