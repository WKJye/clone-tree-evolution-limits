import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! E06-1. The observation event at finite size is hitting, while the all-time
limit lives on survival. On extinct paths high levels are eventually missed.
The same transfer applies to a nonconstant (e.g. two-atom) survival limit. -/
namespace Research.ConditionalHit
open MeasureTheory Set Filter Topology
noncomputable section
open scoped Classical
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

theorem first_hit_test (hit : ℕ → Set Ω) (S : Set Ω)
    (hH : ∀ n, MeasurableSet (hit n)) (hS : MeasurableSet S) (hs : 0 < μ.real S)
    (score : ℝ → Ω → ℝ) (τ : ℕ → Ω → ℝ) (g : Ω → ℝ)
    (hmeas : ∀ n, Measurable (fun ω => score (τ n ω) ω))
    (hpath : ∀ᵐ ω ∂μ, (ω ∈ S → Tendsto (fun t => score t ω) atTop (𝓝 (g ω)) ∧
      Tendsto (fun n => τ n ω) atTop atTop) ∧
      (∀ᶠ n in atTop, ω ∈ hit n ↔ ω ∈ S))
    (f : ℝ → ℝ) (hf : Continuous f) {C : ℝ} (hC : 0 ≤ C) (bound : ∀ x, |f x| ≤ C) :
    Tendsto (fun n => (∫ ω in hit n, f (score (τ n ω) ω) ∂μ) / μ.real (hit n)) atTop
      (𝓝 ((∫ ω in S, f (g ω) ∂μ) / μ.real S)) := by
  classical
  have indicatorLimit (φ : ℝ → ℝ) (hc : Continuous φ) {B : ℝ} (hb : 0 ≤ B)
      (hφ : ∀ x, |φ x| ≤ B) :
      Tendsto (fun n => ∫ ω in hit n, φ (score (τ n ω) ω) ∂μ) atTop (𝓝 (∫ ω in S, φ (g ω) ∂μ)) := by
    simp_rw [← integral_indicator (hH _)]
    rw [← integral_indicator hS]
    apply tendsto_integral_of_dominated_convergence (fun _ => B)
    · intro n
      exact ((hc.measurable.comp (hmeas n)).indicator (hH n)).aestronglyMeasurable
    · exact integrable_const B
    · intro n
      apply ae_of_all
      intro ω
      by_cases hw : ω ∈ hit n
      · simpa [hw, Real.norm_eq_abs] using hφ (score (τ n ω) ω)
      · simpa [hw] using hb
    · filter_upwards [hpath] with ω hh
      by_cases hw : ω ∈ S
      · rw [indicator_of_mem hw]
        apply (hc.continuousAt.tendsto.comp ((hh.1 hw).1.comp (hh.1 hw).2)).congr'
        filter_upwards [hh.2] with n hn
        simp [hn.mpr hw, Function.comp_def]
      · rw [Set.indicator_of_not_mem hw]
        apply tendsto_const_nhds.congr'
        filter_upwards [hh.2] with n hn
        have hnot : ω ∉ hit n := fun hh => hw (hn.mp hh)
        change (0:ℝ) = (hit n).indicator (fun y => φ (score (τ n y) y)) ω
        rw [Set.indicator_of_not_mem hnot]
  have hn := indicatorLimit f hf hC bound
  have hd := indicatorLimit (fun _ => (1:ℝ)) continuous_const zero_le_one (fun _ => by norm_num)
  simp only [setIntegral_const, smul_eq_mul, mul_one] at hd
  exact hn.div hd hs.ne'

/-- Compute a conditional limit whenever the two disjoint surviving classes
carry constant limiting scores, including their variance and atomic law via
the choice of the continuous test. -/
theorem two_atom_integral (A B : Set Ω) (ha : MeasurableSet A) (hb : MeasurableSet B)
    (disj : Disjoint A B) (x y : ℝ) (f : ℝ → ℝ) :
    (∫ ω in A ∪ B, (if ω ∈ A then f x else f y) ∂μ) =
      μ.real A * f x + μ.real B * f y := by
  classical
  have hmes : Integrable (fun ω => if ω ∈ A then f x else f y) μ :=
    Integrable.piecewise ha (integrable_const _).integrableOn (integrable_const _).integrableOn
  rw [setIntegral_union disj hb hmes.integrableOn hmes.integrableOn]
  have h1 : (∫ ω in A, (if ω ∈ A then f x else f y) ∂μ) = ∫ _ in A, f x ∂μ :=
    setIntegral_congr_fun ha (fun ω hw => by simp [hw])
  have h2 : (∫ ω in B, (if ω ∈ A then f x else f y) ∂μ) = ∫ _ in B, f y ∂μ :=
    setIntegral_congr_fun hb (fun ω hw => if_neg (fun h : ω ∈ A => Set.disjoint_left.mp disj h hw))
  rw [h1, h2, setIntegral_const, setIntegral_const]
  rfl

end
end Research.ConditionalHit
