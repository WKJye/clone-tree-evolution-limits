import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-! E06-1, rare mutation at the founder hitting time. On each surviving
trajectory, the discounted founder population has a positive limit. The
result here is L¹ convergence of the reversed-time intensity, leaving the
branching martingale and the later total-population stopping-time change explicit. -/
namespace Research.RareAges
open MeasureTheory Filter Set Topology
noncomputable section

def discounted (r : ℝ) (A : ℝ → ℝ) (t : ℝ) := Real.exp (-r*t) * A t

def intensity (A : ℝ → ℝ) (ν τ : ℕ → ℝ) (n : ℕ) (t : ℝ) :=
  if t ≤ τ n then ν n * A (τ n-t) else 0

theorem intensity_l1 (A : ℝ → ℝ) (ν τ : ℕ → ℝ) {r w θ C : ℝ}
    (hr : 0 < r) (hw : 0 < w) (hC : 0 ≤ C)
    (hA : Measurable A) (hbound : ∀ t, 0 ≤ t → |discounted r A t| ≤ C)
    (limit : Tendsto (discounted r A) atTop (𝓝 w))
    (hit : ∀ n, A (τ n) = n) (ht : Tendsto τ atTop atTop)
    (hrate : Tendsto (fun n : ℕ => n*ν n) atTop (𝓝 θ)) :
    Tendsto (fun n => ∫ t in Ioi (0:ℝ), |intensity A ν τ n t - θ*Real.exp (-r*t)|)
      atTop (𝓝 0) := by
  let c (n : ℕ) := ((n:ℝ)*ν n) / discounted r A (τ n)
  have hc : Tendsto c atTop (𝓝 (θ/w)) := hrate.div (limit.comp ht) hw.ne'
  have hcn : ∀ᶠ n in atTop, |c n| ≤ |θ/w|+1 :=
    (hc.abs.eventually_lt_const (lt_add_one _)).mono (fun _ h => h.le)
  have fact (n : ℕ) (hn : 0 < n) (t : ℝ) (hle : t ≤ τ n) :
      intensity A ν τ n t = (c n * discounted r A (τ n-t)) * Real.exp (-r*t) := by
    have ne : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    unfold intensity c discounted
    rw [if_pos hle, hit]
    field_simp [ne, Real.exp_ne_zero]
    rw [show -(r*(τ n-t)) = -(r*τ n) - (-(r*t)) by ring, Real.exp_sub]
    field_simp
    ring
  have point (t : ℝ) : Tendsto (fun n => intensity A ν τ n t) atTop (𝓝 (θ*Real.exp (-r*t))) := by
    have ht' : Tendsto (fun n => τ n-t) atTop atTop := by
      apply tendsto_atTop.2
      intro a
      filter_upwards [ht.eventually_ge_atTop (a+t)] with n hn
      linarith
    have h := (hc.mul (limit.comp ht')).mul_const (Real.exp (-r*t))
    have hg : θ/w*w = θ := div_mul_cancel₀ _ hw.ne'
    rw [hg] at h
    apply h.congr'
    filter_upwards [ht.eventually_ge_atTop t, eventually_gt_atTop (0:ℕ)] with n htn hn
    exact (fact n hn t htn).symm
  let K := (|θ/w|+1)*C+|θ|
  suffices h : Tendsto (fun n => ∫ t in Ioi (0:ℝ), |intensity A ν τ n t - θ*Real.exp (-r*t)|)
      atTop (𝓝 (∫ _ : ℝ in Ioi (0:ℝ), (0:ℝ))) by simpa using h
  apply tendsto_integral_filter_of_dominated_convergence (fun t => K*Real.exp (-r*t))
  · filter_upwards with n
    have m : Measurable (intensity A ν τ n) := by
      unfold intensity
      exact Measurable.ite measurableSet_Iic (measurable_const.mul
        (hA.comp (measurable_const.sub measurable_id))) measurable_const
    have mm : Measurable (fun t => intensity A ν τ n t - θ*Real.exp (-r*t)) :=
      m.sub (measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul measurable_id)))
    exact (continuous_abs.measurable.comp mm).aestronglyMeasurable
  · filter_upwards [hcn, eventually_gt_atTop (0:ℕ)] with n hn hn'
    apply (ae_restrict_mem measurableSet_Ioi).mono
    intro t htpos
    have he := (Real.exp_pos (-r*t)).le
    rw [Real.norm_eq_abs, abs_abs]
    apply (abs_sub _ _).trans
    rw [abs_mul θ, abs_of_nonneg he]
    unfold K
    rw [add_mul]
    apply add_le_add_right
    by_cases hle : t ≤ τ n
    · rw [fact n hn' t hle, abs_mul, abs_mul, abs_of_nonneg he]
      exact mul_le_mul_of_nonneg_right (mul_le_mul hn (hbound _ (sub_nonneg.mpr hle))
        (abs_nonneg _) (by positivity)) he
    · simp only [intensity, if_neg hle, abs_zero]
      exact mul_nonneg (mul_nonneg (by positivity) hC) he
  · exact (integrableOn_exp_mul_Ioi (neg_neg_of_pos hr) 0).const_mul K
  · apply ae_of_all
    intro t
    simpa using ((point t).sub_const (θ*Real.exp (-r*t))).abs

theorem centered_hitting_time (τ : ℕ → ℝ) {r w : ℝ} (hr : 0 < r) (hw : 0 < w)
    (h : Tendsto (fun n : ℕ => (n:ℝ)*Real.exp (-r*τ n)) atTop (𝓝 w)) :
    Tendsto (fun n : ℕ => τ n - Real.log n/r) atTop (𝓝 (-Real.log w/r)) := by
  have ht := ((Real.continuousAt_log hw.ne').tendsto.comp h).neg.div_const r
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hne : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  change -Real.log ((n:ℝ)*Real.exp (-r*τ n))/r = _
  rw [Real.log_mul hne (Real.exp_ne_zero _), Real.log_exp]
  field_simp
  ring

theorem fixed_level_gap (τ : ℕ → ℝ) {r w : ℝ} (hr : 0 < r) (hw : 0 < w)
    (h : Tendsto (fun n : ℕ => (n:ℝ)*Real.exp (-r*τ n)) atTop (𝓝 w)) (L : ℕ) :
    Tendsto (fun n => τ (n+L)-τ n) atTop (𝓝 0) := by
  have ht := centered_hitting_time τ hr hw h
  have ht' := ht.comp (tendsto_add_atTop_nat L)
  have hr0 : Tendsto (fun n : ℕ => (L:ℝ)/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hr1 : Tendsto (fun n : ℕ => (1:ℝ)+(L:ℝ)/n) atTop (𝓝 1) := by
    simpa using hr0.const_add 1
  have hlog := ((Real.continuousAt_log one_ne_zero).tendsto.comp hr1).div_const r
  have goalLimit := (ht'.sub ht).add hlog
  simp only [sub_self, Real.log_one, zero_div, zero_add] at goalLimit
  apply goalLimit.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hne : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hnL : 0 < ((n:ℝ)+L) := add_pos_of_pos_of_nonneg (by exact_mod_cast hn) (Nat.cast_nonneg L)
  change (τ (n+L) - Real.log (↑(n+L):ℝ)/r - (τ n-Real.log n/r)) + Real.log (1+(L:ℝ)/n)/r = _
  rw [show 1+(L:ℝ)/n = ((n:ℝ)+L)/n by field_simp, Nat.cast_add, Real.log_div hnL.ne' hne]
  ring

/-- Once the alternative hitting time lies between the two adjacent fixed-offset
founder levels, it has the same limit gap. -/
theorem sandwiched_stop (τ σ : ℕ → ℝ) {r w : ℝ} (hr : 0 < r) (hw : 0 < w)
    (h : Tendsto (fun n : ℕ => (n:ℝ)*Real.exp (-r*τ n)) atTop (𝓝 w)) (L : ℕ)
    (hs : ∀ᶠ n in atTop, τ n ≤ σ n ∧ σ n ≤ τ (n+L)) :
    Tendsto (fun n => τ (n+L)-σ n) atTop (𝓝 0) :=
  squeeze_zero' (hs.mono fun _ hi => sub_nonneg.mpr hi.2)
    (hs.mono fun _ hi => sub_le_sub_left hi.1 _) (fixed_level_gap τ hr hw h L)

end
end Research.RareAges
