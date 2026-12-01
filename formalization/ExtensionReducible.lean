import ExtensionEventClock
import Mathlib.Analysis.SpecificLimits.Normed

/-! E06-1 reducible example. Integrate over the lifetime of the entry type.
A is the faster surviving class; B contributes to the other atom only when
no A family survives. -/
namespace Research.Reducible
open MeasureTheory Filter Set Finset Topology
noncomputable section

def silence (d a : ℝ) := ∫ t : ℝ in Ioi 0, d*Real.exp (-d*t)*Real.exp (-a*t)

theorem silence_prob {d a : ℝ} (hd : 0 < d) (ha : 0 ≤ a) :
    silence d a = d/(d+a) := by
  unfold silence
  simp_rw [mul_assoc, ← Real.exp_add, ← add_mul, ← neg_add]
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos (add_pos_of_pos_of_nonneg hd ha)) 0,
    mul_zero, Real.exp_zero, neg_div_neg_eq]
  ring

def fastMass (d a : ℝ) := 1 - silence d a
def slowOnly (d a b : ℝ) := silence d a - silence d (a+b)

theorem entry_mixture {d a b : ℝ} (hd : 0 < d) (ha : 0 < a) (hb : 0 < b) :
    fastMass d a / (fastMass d a + slowOnly d a b) =
      a*(d+a+b)/((d+a)*(a+b)) ∧
    0 < slowOnly d a b ∧ 0 < fastMass d a := by
  have h := add_pos ha hb
  have h1 := add_pos hd ha
  have h2 := add_pos hd h
  unfold fastMass slowOnly
  rw [silence_prob hd ha.le, silence_prob hd h.le]
  constructor
  · rw [show 1-d/(d+a)+(d/(d+a)-d/(d+(a+b))) = (a+b)/(d+(a+b)) by
          field_simp; ring]
    field_simp [h.ne', h1.ne', h2.ne', ha.ne']
    ring_nf
  · constructor
    · exact sub_pos.mpr ((div_lt_div_iff₀ h2 h1).mpr (by nlinarith [mul_pos hd hb]))
    · exact sub_pos.mpr ((div_lt_one h1).mpr (lt_add_of_pos_right _ ha))

theorem explicit_weights :
    fastMass 1 (1/2) / (fastMass 1 (1/2)+slowOnly 1 (1/2) (1/8)) = 13/15 ∧
    slowOnly 1 (1/2) (1/8) / (fastMass 1 (1/2)+slowOnly 1 (1/2) (1/8)) = 2/15 := by
  norm_num [fastMass, slowOnly, silence_prob]

theorem integrable_geometric_tail :
    HasSum (fun n : ℕ => 2*((n:ℝ)+9)*(1/2:ℝ)^(n+9)) (5/64) := by
  have hg := hasSum_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)
  have hk := hasSum_coe_mul_geometric_of_norm_lt_one (r := (1/2:ℝ)) (by norm_num)
  have ht := (hk.add (hg.mul_left 9)).mul_left (2*(1/2:ℝ)^9)
  convert ht using 1
  · funext n
    simp only [pow_add]
    ring
  · norm_num

theorem separated_constants {jA jB : ℝ} (hA : 1/2-5/64 ≤ jA*Real.log 8)
    (hB : jB ≤ 1/(8*Real.log 2)) :
    jB < jA := by
  have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
  rw [show (8:ℝ)=2^3 by norm_num, Real.log_pow] at hA
  have hb := (le_div_iff₀ (mul_pos (by norm_num) hl)).mp hB
  by_contra! hle
  have hm := mul_le_mul_of_nonneg_right hle hl.le
  norm_num at hA
  linarith

/-- A finite set of faster families with positive total asymptotic mass.
Contributions from all slower families and the entry clone may be folded into
the remainders, once shown negligible at the faster scale. -/
theorem family_ratio {I T : Type*} [Fintype I] {l : Filter T} (a b : I → T → ℝ)
    (ar br : T → ℝ) (W : I → ℝ) (j : ℝ) (hW : 0 < ∑ i, W i)
    (ha : ∀ i, Tendsto (a i) l (𝓝 (j*W i))) (hb : ∀ i, Tendsto (b i) l (𝓝 (W i)))
    (h0 : Tendsto ar l (𝓝 0)) (h1 : Tendsto br l (𝓝 0)) :
    Tendsto (fun t => (ar t+∑ i, a i t)/(br t+∑ i, b i t)) l (𝓝 j) := by
  have hn := h0.add (tendsto_finset_sum univ (fun i _ => ha i))
  have hd := h1.add (tendsto_finset_sum univ (fun i _ => hb i))
  simpa [← mul_sum, hW.ne'] using hn.div hd (by simpa using hW.ne')

theorem mixture_variance (w x y : ℝ) :
    w*x^2+(1-w)*y^2-(w*x+(1-w)*y)^2 = w*(1-w)*(x-y)^2 := by ring

end
end Research.Reducible
