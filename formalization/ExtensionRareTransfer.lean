import ExtensionRareAges
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! E06-1. The change in a founder birth rate along a marked continuous-time
jump history and the size of its entropy correction in an O(log N) window. -/
namespace Research.RareAges
open Filter Topology
noncomputable section

/-- Log likelihood of the changed jump channel includes its mark at a jump
and the holding-time survival factor even at an unchanged jump. All other
channels keep their individual intensities. -/
def pathFactor (u : ℝ) (a T : ℝ) (birth : Bool) :=
  (if birth then 1/(1-u) else 1) * Real.exp (-(a*u*T))

theorem one_jump_ratio (a c R T u : ℝ) (ha : 0 < a) (hc : 0 < c)
    (born : Bool) :
    ((if born then a else c) * Real.exp (-R*T)) /
      ((if born then a*(1-u) else c) * Real.exp (-(R-a*u)*T)) =
      pathFactor u a T born := by
  unfold pathFactor
  rw [mul_div_mul_comm, ← Real.exp_sub]
  rw [show -R*T - (-(R-a*u)*T) = -(a*u*T) by ring]
  cases born <;> simp [ha.ne', hc.ne']
  rw [div_mul_eq_div_div, div_self ha.ne', one_div]

theorem path_log_ratio (u : ℝ) (hu : u < 1) (steps : List (ℝ × ℝ × Bool)) :
    Real.log ((steps.map (fun s => pathFactor u s.1 s.2.1 s.2.2)).prod) =
      (steps.map (fun s => if s.2.2 then -Real.log (1-u) else 0)).sum -
      (steps.map (fun s => s.1*u*s.2.1)).sum := by
  have pos (s : ℝ × ℝ × Bool) : 0 < pathFactor u s.1 s.2.1 s.2.2 := by
    unfold pathFactor
    have den := sub_pos.mpr hu
    split_ifs <;> exact mul_pos (by positivity) (Real.exp_pos _)
  have posProd (l : List (ℝ × ℝ × Bool)) :
      0 < (l.map (fun s => pathFactor u s.1 s.2.1 s.2.2)).prod := by
    induction l with
    | nil => simp
    | cons x xs ih => exact mul_pos (pos x) ih
  induction steps with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    rw [Real.log_mul (pos x).ne' (posProd xs).ne', ih]
    unfold pathFactor
    cases x.2.2 <;> simp [Real.log_mul, (sub_pos.mpr hu).ne', Real.log_exp] <;> ring

theorem entropy_correction {u : ℝ} (hu' : u ≤ 1/2) :
    0 ≤ -Real.log (1-u)-u ∧ -Real.log (1-u)-u ≤ 2*u^2 := by
  have h : 0 < 1-u := by linarith
  have hlow := Real.log_le_sub_one_of_pos h
  have hhigh := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [Real.log_inv] at hhigh
  constructor
  · linarith
  · have hi : (1-u)⁻¹ - 1 - u = u^2/(1-u) := by field_simp; ring
    have hlast : u^2/(1-u) ≤ 2*u^2 := (div_le_iff₀ h).mpr (by nlinarith [mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hu')])
    linarith

theorem rate_error_vanishes (u : ℕ → ℝ) {θ : ℝ}
    (hu : Tendsto (fun n : ℕ => (n:ℝ)*u n) atTop (𝓝 θ)) :
    Tendsto (fun n : ℕ => (n:ℝ) * Real.log n * (u n)^2) atTop (𝓝 0) := by
  have hh := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hsq := (hu.pow 2).mul hh
  simp only [mul_zero] at hsq
  apply hsq.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  change ((n:ℝ)*u n)^2*(Real.log n/(n:ℝ)) = _
  field_simp
  ring

/-- Uniform control of joint event mass and success mass passes to the
conditional experiment, even when the two models have different success rates. -/
theorem conditional_tv_bound {x y h k ε : ℝ} (hh : 0 < h) (hk : 0 < k)
    (hy : 0 ≤ y) (hyk : y ≤ k) (hxy : |x-y| ≤ ε) (hhk : |h-k| ≤ ε) :
    |x/h-y/k| ≤ 2*ε/h := by
  have idn : x/h-y/k = ((x-y)+(y/k)*(k-h))/h := by field_simp; ring
  rw [idn, abs_div, abs_of_pos hh]
  apply div_le_div_of_nonneg_right _ hh.le
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_nonneg (div_nonneg hy hk.le), abs_sub_comm k h]
  have frac := (div_le_one hk).mpr hyk
  linarith [mul_le_mul frac hhk (abs_nonneg _) zero_le_one]

end
end Research.RareAges
