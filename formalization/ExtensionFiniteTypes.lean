import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

namespace Research.FiniteTypes
open Finset Filter
open scoped Topology
noncomputable section

/-- The Markov generator eigenfunction identity gives a normalized discounted
jump kernel. R is the sum of the event rates, H the current reproductive value. -/
theorem tilted_normalized {ι : Type*} [Fintype ι] (rate nextH : ι → ℝ)
    {R H r : ℝ} (ht : ∑ i, rate i = R)
    (he : ∑ i, rate i * (nextH i-H) = r*H)
    (hp : 0 < R+r) (hH : 0 < H) :
    ∑ i, (rate i / (R+r)) * (nextH i / H) = 1 := by
  simp_rw [mul_sub] at he
  rw [sum_sub_distrib, ← sum_mul, ht] at he
  simp_rw [div_mul_div_comm, ← sum_div]
  apply (div_eq_iff (mul_pos hp hH).ne').2
  linarith only [he, show (R+r)*H = R*H+r*H by ring]

/-- Along a non-extinct finite path the eigenfunction factors cancel, including
the initial and terminal factors used by the root payoff calculation. -/
theorem tilted_path (k : ℕ) (H q : ℕ → ℝ) (positive : ∀ i, 0 < H i) :
    (∏ i ∈ range k, q i * (H (i+1)/H i)) =
      (∏ i ∈ range k, q i) * (H k/H 0) := by
  induction k with
  | zero => simp [(positive 0).ne']
  | succ k ih =>
    simp only [prod_range_succ, ih]
    field_simp [(positive k).ne', (positive 0).ne']
    ring

/-- Conditional payoff enclosure when the total hitting mass has been solved
exactly on the projected type-count process. -/
theorem hitting_bounds {h w v x : ℝ} (hh : 0 < h) (hx : 0 ≤ x) (hr : x ≤ h-v) :
    w/h ≤ (w+x)/h ∧ (w+x)/h ≤ (w+h-v)/h := by
  constructor <;> apply (div_le_div_iff_of_pos_right hh).2 <;> linarith

/-- A finite type mixture of the hit-level root approximations. Each
coordinate convergence is a separate probabilistic input. -/
theorem hit_level_mean_limit {ι : Type*} [Fintype ι] (w h g : ι → ℝ)
    (a : ℕ → ι → ℝ) (ha : ∀ i, Tendsto (fun k => h i * a k i) atTop (𝓝 (g i))) :
    Tendsto (fun k => (∑ i, w i * (h i * a k i)) / (∑ i, w i * h i))
      atTop (𝓝 ((∑ i, w i * g i) / (∑ i, w i * h i))) := by
  exact (tendsto_finset_sum _ (fun i _ => (ha i).const_mul (w i))).div_const _

/-- Conditional on m branches, sum the product of retained intensities over
all ordered abundance lists in a cutoff set, without enumerating permutations. -/
theorem ordered_intensities {ι : Type*} [Fintype ι] (w : ι → ℝ) (m : ℕ) :
    (∑ x : Fin m → ι, ∏ i, w (x i)) = (∑ x, w x)^m := by
  classical
  simpa using (Fintype.prod_sum (fun (_ : Fin m) (j : ι) => w j)).symm

/-- Exact retained mass for any finite abundance alphabet and any cutoff on
the number of Poisson branches, including the empty branch configuration. -/
theorem poisson_cutoff {ι : Type*} [Fintype ι] (w : ι → ℝ) (Λ : ℝ) (M : ℕ) :
    (∑ m ∈ range (M+1), ∑ x : Fin m → ι,
      (Real.exp (-Λ) / m.factorial) * ∏ i, w (x i)) =
      Real.exp (-Λ) * ∑ m ∈ range (M+1), ((∑ i, w i)^m / m.factorial) := by
  simp_rw [← mul_sum, ordered_intensities, div_mul_eq_mul_div, mul_div_assoc, mul_sum]

end
end Research.FiniteTypes
