import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! Exponential holding times for E06 and E06-6. Integrals are taken in the
positive waiting-time coordinates of the jump histories. -/
namespace Research.EventClock
open MeasureTheory Set Finset
noncomputable section

theorem exponential_tail {r : ℝ} (hr : 0 < r) (y : ℝ) :
    (∫ t : ℝ in Ioi y, r * Real.exp (-(r*t))) = Real.exp (-(r*y)) := by
  simp_rw [← neg_mul]
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hr)]
  field_simp

/-- Density that clock i rings at t and every competing independent clock is still alive. -/
def firstDensity {X : Type*} [Fintype X] [DecidableEq X] (r : X → ℝ) (i : X) (t : ℝ) :=
  (r i * Real.exp (-(r i*t))) * ∏ j ∈ univ.erase i, Real.exp (-(r j*t))

theorem first_density {X : Type*} [Fintype X] [DecidableEq X] (r : X → ℝ) (i : X) (t : ℝ) :
    firstDensity r i t = r i * Real.exp (-((∑ j, r j)*t)) := by
  unfold firstDensity
  rw [mul_assoc, ← Real.exp_sum, ← Real.exp_add]
  congr 2
  simp_rw [← neg_mul, ← sum_mul]
  rw [← add_mul, ← sum_neg_distrib, ← add_sum_erase univ (fun j => -r j) (mem_univ i)]

theorem first_clock_probability {X : Type*} [Fintype X] [DecidableEq X] (r : X → ℝ) (i : X)
    (hr : 0 < ∑ j, r j) : (∫ t : ℝ in Ioi 0, firstDensity r i t) = r i / ∑ j, r j := by
  simp_rw [first_density, ← neg_mul]
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hr)]
  simp [div_eq_mul_inv]

/-- Equal-rate cells give the uniform parent rule used in the recursive-tree history. -/
theorem uniform_parent {n : ℕ} (i : Fin n) {b : ℝ} (hb : 0 < b) :
    (∫ t : ℝ in Ioi 0, firstDensity (fun _ : Fin n => b) i t) = 1/(n : ℝ) := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsum : 0 < ∑ _ : Fin n, b := by simpa using mul_pos hn' hb
  rw [first_clock_probability _ _ hsum]
  simp
  field_simp
  ring

/-- Integrating both holding-time densities over t₂ > x t₁ gives the survival
function of the ratio t₂/t₁, conditional on the prescribed event history. -/
theorem ratio_tail {r s x : ℝ} (hr : 0 < r) (hs : 0 < s) (hx : 0 ≤ x) :
    (∫ t : ℝ in Ioi 0, (r * Real.exp (-(r*t))) *
      ∫ v : ℝ in Ioi (x*t), s * Real.exp (-(s*v))) = r/(r+s*x) := by
  simp_rw [exponential_tail hs, mul_assoc, ← Real.exp_add]
  have eq (t : ℝ) : -(r*t) + -(s*(x*t)) = (-(r+s*x))*t := by ring
  simp_rw [eq]
  have hrate : 0 < r+s*x := add_pos_of_pos_of_nonneg hr (mul_nonneg hs.le hx)
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hrate)]
  rw [mul_zero, Real.exp_zero, neg_div_neg_eq]
  ring

def ratioCDF (r s x : ℝ) := s*x/(r+s*x)

theorem ratio_cdf {r s x : ℝ} (hr : 0 < r) (hs : 0 < s) (hx : 0 ≤ x) :
    1 - (∫ t : ℝ in Ioi 0, (r * Real.exp (-(r*t))) *
      ∫ v : ℝ in Ioi (x*t), s * Real.exp (-(s*v))) = ratioCDF r s x := by
  rw [ratio_tail hr hs hx]
  unfold ratioCDF
  field_simp [ne_of_gt (add_pos_of_pos_of_nonneg hr (mul_nonneg hs.le hx))]

theorem ratio_density {r s x : ℝ} (hr : 0 < r) (hs : 0 < s) (hx : 0 ≤ x) :
    HasDerivAt (ratioCDF r s) (r*s/(r+s*x)^2) x := by
  have hd := (hasDerivAt_id x).const_mul s
  have den := add_pos_of_pos_of_nonneg hr (mul_nonneg hs.le hx)
  convert hd.div (hd.const_add r) den.ne' using 1
  simp [ratioCDF]
  ring

theorem ratio_power {r s A α : ℝ} (hr : 0 < r) (hs : 0 < s) (hA : 0 < A)
    (hα : 0 < α) (hα' : α < 1) :
    let cut := α*r/((1-α)*s)
    ratioCDF r s cut = α ∧ ratioCDF r (A*s) cut = A*α/(1-α+A*α) := by
  dsimp [ratioCDF]
  have h1 := sub_pos.mpr hα'
  have h2 : 0 < 1-α+A*α := add_pos h1 (mul_pos hA hα)
  have d1 : 0 < r + s * (α*r/((1-α)*s)) := by positivity
  have d2 : 0 < r + A*s * (α*r/((1-α)*s)) := by positivity
  constructor <;> field_simp [h1.ne', hs.ne', d1.ne', d2.ne', h2.ne'] <;> ring

end
end Research.EventClock
