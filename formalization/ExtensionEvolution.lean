import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Finite, neutral, marked recursive trees (E06). A surviving candidate is a
cell whose root path includes every marked birth so far. Conditional on having
g candidates in a population n, a uniformly chosen parent is a candidate with
probability g/n. An unmarked child inherits its parent's status. A marked child
removes every old candidate and is itself a candidate exactly when its parent was.
Thus positive candidate count means that all the marks lie on one lineage. -/

noncomputable section

namespace Research.Evolution

/-- One uniformly parented birth, integrating out the mark and the parent. -/
def birth (p : ℝ) (n g : ℕ) (f : ℕ → ℝ) : ℝ :=
  let a := (g : ℝ) / n
  (1-p) * (a*f (g+1) + (1-a)*f g) + p * (a*f 1 + (1-a)*f 0)

/-- Expected payoff after t births, starting with one unmarked founder. -/
def mean (p : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, f => f 1
  | t+1, f => mean p t (fun g => birth p (t+1) g f)

theorem mean_linear (p a b : ℝ) (t : ℕ) (f h : ℕ → ℝ) :
    mean p t (fun g => a * f g + b * h g) = a * mean p t f + b * mean p t h := by
  induction t generalizing f h with
  | zero => rfl
  | succ t ih =>
    simp only [mean]
    rw [← ih]
    congr 1
    funext g
    unfold birth
    ring

def onLine (g : ℕ) : ℝ := if g = 0 then 0 else 1

theorem birth_line (p : ℝ) (n g : ℕ) :
    birth p n g onLine = (1-p) * onLine g + (p/n) * g := by
  cases g with
  | zero => simp [birth, onLine]
  | succ g => simp [birth, onLine]; ring

theorem birth_count (p : ℝ) (n g : ℕ) :
    birth p n g (fun i => (i : ℝ)) = ((1-p) + 1/n) * g := by
  simp [birth]
  ring

/-- Exact zero-coded atom and expected candidate fraction at population t+1.
The fraction is w_(t+2) in E06, and the first coordinate also includes the
no-mark trajectory, which has mass (1-p)^t. -/
def zeroRec (p : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 1)
  | t+1 =>
    let (z,w) := zeroRec p t
    ((1-p)*z + p*w, ((1-p) + p/(t+2))*w)

theorem line_law (p : ℝ) (t : ℕ) :
    (zeroRec p t).1 = mean p t onLine ∧
    (zeroRec p t).2 = mean p t (fun i => (i : ℝ)) / (t+1) := by
  induction t with
  | zero => simp [zeroRec, mean, onLine]
  | succ t ih =>
    obtain ⟨hz, hw⟩ := ih
    have hn : (t : ℝ)+1 ≠ 0 := by positivity
    have hm : (t : ℝ)+2 ≠ 0 := by positivity
    constructor
    · simp only [zeroRec, mean, birth_line, Nat.cast_add, Nat.cast_one]
      rw [mean_linear, hz, hw]
      ring
    · simp only [zeroRec, mean, birth_count, Nat.cast_add, Nat.cast_one, Nat.cast_succ]
      have hlin := mean_linear p ((1-p)+1/((t : ℝ)+1)) 0 t
        (fun i => (i : ℝ)) (fun _ => 0)
      simp only [zero_mul, add_zero] at hlin
      rw [hlin, hw]
      rw [show (t : ℝ)+1+1 = t+2 by ring]
      field_simp
      ring

/-- If every birth is marked, the tree remains a chain precisely when each
successive uniform parent is the tip, giving the reciprocal factorial. -/
theorem all_marked (t : ℕ) :
    (zeroRec 1 t).1 = 1 / (t.factorial : ℝ) ∧
    (zeroRec 1 t).2 = 1 / ((t+1).factorial : ℝ) := by
  induction t with
  | zero => norm_num [zeroRec]
  | succ t ih =>
    simp only [zeroRec, sub_self, zero_mul, zero_add, one_mul, ih.2]
    constructor
    · trivial
    · rw [Nat.factorial_succ (t+1), Nat.cast_mul]
      push_cast
      rw [one_div_mul_one_div]
      congr 2
      ring

/-- Multiplying each successful path weight by the same positive factor leaves
every event probability unchanged after conditioning on that finite path set. -/
theorem conditioned_weights {ι : Type*} (paths : Finset ι) (event weight : ι → ℝ)
    {c : ℝ} (hc : c ≠ 0) :
    (∑ i ∈ paths, c * weight i * event i) / (∑ i ∈ paths, c * weight i) =
    (∑ i ∈ paths, weight i * event i) / (∑ i ∈ paths, weight i) := by
  simp_rw [mul_assoc, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ hc

/-- Neutral birth and death paths hitting a level a steps above their start have
a constant likelihood ratio when up and down probabilities are interchanged. -/
theorem swap_path (p q : ℝ) (hq : q ≠ 0) (deaths gain : ℕ) (marks : ℝ) :
    p^(deaths+gain)*q^deaths*marks =
    (p/q)^gain * (q^(deaths+gain)*p^deaths*marks) := by
  rw [div_pow, pow_add, pow_add]
  field_simp
  ring

/-- Sharp partial-enumeration bounds. v is recorded successful mass, w its
recorded event mass, r unresolved mass, t its eventual successful part,
and x the part of t in the event. -/
theorem unresolved_interval {v w r t x : ℝ} (hw : 0 ≤ w) (hwv : w ≤ v)
    (hx : 0 ≤ x) (hxt : x ≤ t) (htr : t ≤ r) (hs : 0 < v+t) :
    w/(v+r) ≤ (w+x)/(v+t) ∧ (w+x)/(v+t) ≤ (w+r)/(v+r) := by
  have hr : 0 < v+r := by linarith
  have hv : 0 ≤ v := le_trans hw hwv
  constructor
  · apply (div_le_div_iff₀ hr hs).2
    nlinarith [mul_nonneg hw (sub_nonneg.mpr htr), mul_nonneg hx hr.le]
  · apply (div_le_div_iff₀ hs hr).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hwv) (sub_nonneg.mpr htr),
      mul_nonneg (sub_nonneg.mpr hxt) hr.le]

end Research.Evolution
