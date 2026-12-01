import ExtensionPoissonStars
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.SpecialFunctions.Integrals

/-! Neutral special case of the rare-family size mixture in E06. The integer
index n represents n+1 cells. The equal-size probability uses two independent
draws conditional on exactly two mutant families. -/
namespace Research.RareStars.Neutral
open MeasureTheory Filter Topology Finset Real

noncomputable section

def sizeProb (n : ℕ) : ℝ := 1 / (((n:ℝ)+1)*(n+2))

private theorem partial_fraction {x : ℝ} (hx : 0 ≤ x) :
    1/(x+1)-1/(x+2) = 1/((x+1)*(x+2)) := by
  field_simp [show x+1 ≠ 0 by linarith, show x+2 ≠ 0 by linarith]
  ring

theorem neutral_mixture (n : ℕ) :
    (∫ x : ℝ in (0 : ℝ)..1, x*(1-x)^n) = sizeProb n := by
  have J (k : ℕ) : (∫ x : ℝ in (0 : ℝ)..1, (1-x)^k) = 1/((k:ℝ)+1) := by
    rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^k) 1]
    simp [integral_pow]
  have en (x : ℝ) : x*(1-x)^n = (1-x)^n-(1-x)^(n+1) := by rw [pow_succ]; ring
  simp_rw [en]
  rw [intervalIntegral.integral_sub, J, J]
  · simpa [sizeProb, Nat.cast_succ, add_assoc, show (1:ℝ)+1=2 by norm_num] using partial_fraction (Nat.cast_nonneg n)
  · exact (by fun_prop : Continuous (fun x : ℝ => (1-x)^n)).intervalIntegrable _ _
  · exact (by fun_prop : Continuous (fun x : ℝ => (1-x)^(n+1))).intervalIntegrable _ _

theorem size_partial_sum (k : ℕ) :
    ∑ n ∈ range k, sizeProb n = 1-1/((k:ℝ)+1) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [sum_range_succ, ih]
    have e := partial_fraction (Nat.cast_nonneg (α := ℝ) k)
    simp only [sizeProb, Nat.cast_succ]
    rw [← e, add_assoc (k:ℝ) 1 1]
    norm_num

theorem size_law : HasSum sizeProb 1 := by
  have hn (n : ℕ) : 0 ≤ sizeProb n := by unfold sizeProb; positivity
  apply (hasSum_iff_tendsto_nat_of_nonneg hn 1).2
  simp_rw [size_partial_sum]
  have h0 : Tendsto (fun n : ℕ => (1:ℝ)/((n:ℝ)+1)) atTop (𝓝 0) := by
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  simpa using (tendsto_const_nhds (x := (1:ℝ))).sub h0

theorem same_size_two_families :
    HasSum (fun n => sizeProb n ^ 2) (π^2/3-3) := by
  have h1 : HasSum (fun n : ℕ => 1/((n:ℝ)+1)^2) (π^2/6) := by
    simpa using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  have h2 : HasSum (fun n : ℕ => 1/((n:ℝ)+2)^2) (π^2/6-1) := by
    simpa [Finset.sum_range_succ] using (hasSum_nat_add_iff' 2).mpr hasSum_zeta_two
  have hf := (h1.add h2).sub (size_law.mul_left 2)
  convert hf using 1
  · ext n
    simp only [Pi.sub_apply, Pi.add_apply, sizeProb]
    field_simp
    ring
  · ring

end
end Research.RareStars.Neutral
