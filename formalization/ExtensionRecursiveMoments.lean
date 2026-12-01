import ExtensionLineage
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Marked depths in the finite random recursive tree, under the actual
parent-uniform labelled history law used by E06. Index t counts births
after the founder, so the population is t+1. -/
noncomputable section
namespace Research.Evolution
open Finset

def markedDepth {n} (s : History n) (i : Fin n) := (s.path i ∩ s.marks).card

theorem markedDepth_old {n} (s : History n) (i j : Fin n) (b : Bool) :
    markedDepth (addCell s i b) j.castSucc = markedDepth s j := by
  have hf : n ∉ s.path j := fun h => (Nat.lt_irrefl _) (s.pathBound _ _ h)
  unfold markedDepth
  congr 1
  ext k
  cases b <;> simp only [addCell, Fin.lastCases_castSucc, Bool.false_eq_true,
    ↓reduceIte, mem_inter, mem_insert]
  constructor
  · rintro ⟨h,hk|hm⟩
    · exact (hf (hk ▸ h)).elim
    · exact ⟨h,hm⟩
  · exact fun h => ⟨h.1,Or.inr h.2⟩

theorem markedDepth_new {n} (s : History n) (i : Fin n) (b : Bool) :
    markedDepth (addCell s i b) (Fin.last n) = markedDepth s i + (if b then 1 else 0) := by
  have hf : n ∉ s.marks := fun h => (Nat.lt_irrefl _) (s.markBound _ h)
  unfold markedDepth
  cases b
  · simp only [addCell, Fin.lastCases_last, Bool.false_eq_true, ↓reduceIte, add_zero]
    congr 1
    ext k
    simp only [mem_inter, mem_insert]
    constructor
    · rintro ⟨hk|hi,hm⟩
      · exact (hf (hk ▸ hm)).elim
      · exact ⟨hi,hm⟩
    · exact fun h => ⟨Or.inr h.1,h.2⟩
  · simp only [addCell, Fin.lastCases_last, ↓reduceIte]
    rw [show insert n (s.path i) ∩ insert n s.marks = insert n (s.path i ∩ s.marks) by
      ext k; simp only [mem_inter,mem_insert]; tauto]
    exact card_insert_of_not_mem (fun h => hf (mem_inter.mp h).2)

def cellSum {n} (s : History n) (f : ℕ → ℝ) := ∑ i, f (markedDepth s i)

def cellAverage {n} (s : History n) (f : ℕ → ℝ) := cellSum s f / n

theorem cellSum_addCell {n} (s : History n) (i : Fin n) (b : Bool) (f : ℕ → ℝ) :
    cellSum (addCell s i b) f =
      cellSum s f + f (markedDepth s i + (if b then 1 else 0)) := by
  unfold cellSum
  rw [Fin.sum_univ_castSucc, markedDepth_new]
  simp only [markedDepth_old]

private theorem fullBirth_linear {n} (p a b : ℝ) (s : History n) (f g : History (n+1) → ℝ) :
    fullBirth p s (fun u => a*f u+b*g u) = a*fullBirth p s f+b*fullBirth p s g := by
  simp only [fullBirth, sum_add_distrib, ← mul_sum]
  ring

theorem pathMean_linear (p a b : ℝ) (n : ℕ) (f g : History (n+1) → ℝ) :
    pathMean p n (fun u => a*f u+b*g u) = a*pathMean p n f+b*pathMean p n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pathMean,fullBirth_linear]
    exact ih _ _

theorem fullBirth_const {n} (hn : 0 < n) (p v : ℝ) (s : History n) :
    fullBirth p s (fun _ => v) = v := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [fullBirth,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp [hn']
  ring

theorem pathMean_const (p v : ℝ) (n : ℕ) : pathMean p n (fun _ => v) = v := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [pathMean, fullBirth_const (Nat.succ_pos n)] using ih

theorem pathMean_mono {p : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1) (n : ℕ)
    (f g : History (n+1) → ℝ) (h : ∀ t, f t ≤ g t) : pathMean p n f ≤ pathMean p n g := by
  induction n with
  | zero => exact h _
  | succ n ih =>
    apply ih
    intro s
    unfold fullBirth
    apply add_le_add <;> apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _) <;>
      apply mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => h _))
    · linarith
    · exact hp

/-- Mean score of a uniform cell in a random marked tree. -/
def uniformCell (p : ℝ) (n : ℕ) (f : ℕ → ℝ) := pathMean p n (fun s => cellAverage s f)

private theorem fullBirth_average {n} (hn : 0<n) (p : ℝ) (s : History n) (f : ℕ → ℝ) :
    fullBirth p s (fun u => cellAverage u f) =
    (1-p/(n+1:ℝ))*cellAverage s f + (p/(n+1:ℝ))*cellAverage s (fun j => f (j+1)) := by
  have h₁ : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h₂ : (n:ℝ)+1 ≠ 0 := by positivity
  simp only [fullBirth,cellAverage,cellSum_addCell, Bool.false_eq_true, ↓reduceIte, add_zero,
    Nat.cast_succ, ← sum_div, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,nsmul_eq_mul]
  change (1-p)*((_ + cellSum s f) / _) / _ + p*((_ + cellSum s (fun j => f (j+1))) / _) / _ = _
  field_simp [h₁,h₂]
  ring

/-- Exact marginal transition, including p=0 and p=1. -/
theorem uniformCell_step (p : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    uniformCell p (n+1) f = (1-p/(n+2:ℝ))*uniformCell p n f +
      (p/(n+2:ℝ))*uniformCell p n (fun j => f (j+1)) := by
  unfold uniformCell
  simp only [pathMean,fullBirth_average (Nat.succ_pos n), Nat.cast_succ]
  rw [pathMean_linear]
  ring

theorem uniformCell_zero (p : ℝ) (f : ℕ → ℝ) : uniformCell p 0 f = f 0 := by
  simp [uniformCell,pathMean,cellAverage,cellSum,markedDepth,founder]

private theorem uniformCell_linear (p a b : ℝ) (n : ℕ) (f g : ℕ → ℝ) :
    uniformCell p n (fun j => a*f j+b*g j) = a*uniformCell p n f+b*uniformCell p n g := by
  have hc (s : History (n+1)) : cellAverage s (fun j => a*f j+b*g j) =
      a*cellAverage s f+b*cellAverage s g := by
    simp only [cellAverage,cellSum,sum_add_distrib,← mul_sum]
    ring
  simp only [uniformCell, hc, pathMean_linear]

private theorem uniformCell_const (p v : ℝ) (n : ℕ) : uniformCell p n (fun _ => v) = v := by
  have hc (s : History (n+1)) : cellAverage s (fun _ => v)=v := by
    simp only [cellAverage,cellSum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
  simp only [uniformCell,hc,pathMean_const]

/-- The PGF is the product of Bernoulli PGFs with probabilities p/h,
2 ≤ h ≤ n+1. Here n is the number of births beyond the founder. -/
theorem uniformCell_pgf (p z : ℝ) (n : ℕ) :
    uniformCell p n (fun k => z^k) = ∏ j ∈ range n, (1+p*(z-1)/(j+2:ℝ)) := by
  induction n with
  | zero => simp [uniformCell_zero]
  | succ n ih =>
    have h := uniformCell_linear p z 0 n (fun k => z^k) (fun _ => 0)
    simp only [zero_mul,add_zero] at h
    have hshift : uniformCell p n (fun k => z^(k+1)) = z*uniformCell p n (fun k => z^k) := by
      simpa only [pow_succ',Nat.add_comm] using h
    rw [uniformCell_step,hshift,ih, prod_range_succ]
    ring


/-- Exact centered second moment for any center, at the level of the full
tree law followed by uniform sampling of a cell. -/
theorem uniformCell_centered (p : ℝ) (n : ℕ) (c : ℝ) :
    let u := fun j : ℕ => p/(j+2:ℝ)
    uniformCell p n (fun k => ((k:ℝ)-c)^2) =
      ((∑ j ∈ range n, u j)-c)^2 + ∑ j ∈ range n, u j*(1-u j) := by
  dsimp only
  induction n generalizing c with
  | zero => simp [uniformCell_zero]
  | succ n ih =>
    rw [uniformCell_step]
    have hh : (fun k : ℕ => ((↑(k+1):ℝ)-c)^2) = (fun k : ℕ => ((k:ℝ)-(c-1))^2) := by
      funext k
      push_cast
      ring
    rw [hh, ih c, ih (c-1),sum_range_succ,sum_range_succ]
    ring

/-- Mark count for a specified newborn, with uniformly chosen parent. -/
theorem newborn_pgf (p z : ℝ) (n : ℕ) :
    pathMean p (n+1) (fun s => z^(markedDepth s (Fin.last (n+1)))) =
      (1+p*(z-1)) * ∏ j ∈ range n, (1+p*(z-1)/(j+2:ℝ)) := by
  have h (s : History (n+1)) : fullBirth p s (fun u => z^(markedDepth u (Fin.last (n+1)))) =
      (1+p*(z-1))*cellAverage s (fun j => z^j) := by
    simp only [fullBirth,markedDepth_new,Bool.false_eq_true,↓reduceIte,add_zero,
      pow_succ', ← mul_sum,cellAverage,cellSum]
    ring
  simp only [pathMean,h]
  have hl := pathMean_linear p (1+p*(z-1)) 0 n (fun s => cellAverage s (fun j => z^j)) (fun _ => 0)
  simp only [zero_mul,add_zero] at hl
  rw [hl]
  exact congrArg _ (uniformCell_pgf p z n)

/-- Elementary bounds with an explicit endpoint correction, obtained from
the two tangential logarithm inequalities at consecutive integers. -/
theorem depth_harmonic_bounds (n : ℕ) :
    (∑ j ∈ range n, 1/(j+2:ℝ)) ≤ Real.log (n+1:ℝ) ∧
    Real.log (n+1:ℝ) ≤ (∑ j ∈ range n, 1/(j+2:ℝ)) + 1 - 1/(n+1:ℝ) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    let a := (n:ℝ)+1
    let b := (n:ℝ)+2
    have ha : 0 < a := by dsimp [a];positivity
    have hb : 0 < b := by dsimp [b];positivity
    have hd : b=a+1 := by dsimp [a,b];ring
    have h₁ := Real.log_le_sub_one_of_pos (div_pos ha hb)
    have h₂ := Real.log_le_sub_one_of_pos (div_pos hb ha)
    rw [Real.log_div ha.ne' hb.ne'] at h₁
    rw [Real.log_div hb.ne' ha.ne'] at h₂
    have h₃ : a/b - 1 = -(1/b) := by field_simp [hb.ne'];linarith
    have h₄ : b/a - 1 = 1/a := by field_simp [ha.ne'];linarith
    rw [h₃] at h₁
    rw [h₄] at h₂
    rw [sum_range_succ]
    have hcast : ((n+1:ℕ):ℝ)+1=b := by dsimp [b];push_cast;ring
    rw [hcast]
    change _ + 1/b ≤ Real.log b ∧ Real.log b ≤ _ + 1/b + 1 - 1/b
    change _ ≤ Real.log a ∧ Real.log a ≤ _ + 1 - 1/a at ih
    constructor <;> linarith [ih.1,ih.2]

private theorem average_square {n : ℕ} (hn : 0<n) (s : History n) (c : ℝ) :
    (cellAverage s Nat.cast - c)^2 ≤ cellAverage s (fun j => ((j:ℝ)-c)^2) := by
  let m := cellAverage s Nat.cast
  have hm : ∑ i, (markedDepth s i : ℝ) = (n:ℝ)*m := by
    have h : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    dsimp [m,cellAverage,cellSum]
    field_simp [h]
  have hex (i : Fin n) : ((markedDepth s i:ℝ)-c)^2 =
      ((markedDepth s i:ℝ)-m)^2 + 2*(m-c)*(markedDepth s i) + (c^2-m^2) := by ring
  have hpos : 0 ≤ ∑ i, ((markedDepth s i:ℝ)-m)^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  change (m-c)^2 ≤ (∑ i, ((markedDepth s i:ℝ)-c)^2) / n
  apply (le_div_iff₀ (by exact_mod_cast hn)).mpr
  simp only [hex,sum_add_distrib,← mul_sum,hm,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  linarith

/-- A finite version of E06 (1) before dividing by the square of log N.
The average is B_N/N on the labelled history; no independence between
cells within the same tree is assumed. -/
theorem marked_depth_concentration {p : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1) (n : ℕ) :
    pathMean p n (fun s => (cellAverage s Nat.cast - p*Real.log (n+1:ℝ))^2) ≤
      p*Real.log (n+1:ℝ) + p^2 := by
  apply le_trans (pathMean_mono hp h1 n _ _ (fun s => average_square (Nat.succ_pos n) s _))
  change uniformCell p n (fun j => ((j:ℝ)-p*Real.log (n+1:ℝ))^2) ≤ _
  rw [uniformCell_centered]
  let H := ∑ j ∈ range n, 1/(j+2:ℝ)
  have hsum : (∑ j ∈ range n, p/(j+2:ℝ)) = p*H := by
    dsimp [H]
    rw [mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)
  have hvar : (∑ j ∈ range n, p/(j+2:ℝ)*(1-p/(j+2:ℝ))) ≤ p*H := by
    rw [← hsum]
    apply sum_le_sum
    intro j _
    nlinarith [sq_nonneg (p/(j+2:ℝ))]
  have hH := depth_harmonic_bounds n
  change H ≤ _ ∧ _ ≤ H + 1 - _ at hH
  have ht : 0 ≤ 1/(n+1:ℝ) := by positivity
  have hleft : -p ≤ p*H-p*Real.log (n+1:ℝ) := by
    have h : Real.log (n+1:ℝ) ≤ H+1 := by linarith [hH.2]
    nlinarith [mul_le_mul_of_nonneg_left h hp]
  have hright : p*H-p*Real.log (n+1:ℝ) ≤ 0 := sub_nonpos.mpr (mul_le_mul_of_nonneg_left hH.1 hp)
  rw [hsum]
  nlinarith [mul_nonneg (sub_nonneg.mpr (show p*H-p*Real.log (n+1:ℝ) ≤ p by linarith))
      (sub_nonneg.mpr hleft)]

theorem pathMean_scale (p a : ℝ) (n : ℕ) (f : History (n+1) → ℝ) :
    pathMean p n (fun s => a*f s) = a*pathMean p n f := by
  simpa only [zero_mul,add_zero] using pathMean_linear p a 0 n f (fun _ => 0)

/-- E06 (1), with explicit bound p/log N + (p/log N)^2, N=n+1≥2. -/
theorem normalized_marked_depth_concentration {p : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1)
    (n : ℕ) (hn : 0 < n) :
    pathMean p n (fun s => (cellSum s Nat.cast / ((n+1:ℝ)*Real.log (n+1:ℝ)) - p)^2) ≤
      p/Real.log (n+1:ℝ) + (p/Real.log (n+1:ℝ))^2 := by
  let N := (n+1:ℝ)
  let L := Real.log N
  have hN : 0 < N := by dsimp [N];positivity
  have hL : 0 < L := Real.log_pos (by dsimp [N];exact_mod_cast (show 1 < n+1 by omega))
  have he (s : History (n+1)) :
      (cellSum s Nat.cast/(N*L) - p)^2 = (1/L^2)*(cellAverage s Nat.cast-p*L)^2 := by
    simp only [cellAverage,Nat.cast_succ]
    change (_/(N*L)-p)^2 = (1/L^2)*(_/N-p*L)^2
    field_simp [hN.ne',hL.ne']
    ring
  change pathMean p n (fun s => (cellSum s Nat.cast/(N*L)-p)^2) ≤ p/L+(p/L)^2
  simp only [he, pathMean_scale]
  calc
    _ ≤ (1/L^2)*(p*L+p^2) := mul_le_mul_of_nonneg_left (marked_depth_concentration hp h1 n) (by positivity)
    _ = _ := by field_simp [hL.ne'];ring

/-- Descendants including the founder of the subtree. The query label
is the zero-based birth order in the recursive tree. -/
def descendantCount {n} (s : History n) (v : ℕ) : ℕ :=
  ∑ i, if v ∈ s.path i then 1 else 0

theorem descendantCount_existing {n v : ℕ} (hv : v<n) (s : History n) (i : Fin n) (b : Bool) :
    descendantCount (addCell s i b) v = descendantCount s v + (if v ∈ s.path i then 1 else 0) := by
  unfold descendantCount
  rw [Fin.sum_univ_castSucc]
  simp [addCell,hv.ne]

theorem descendantCount_new {n : ℕ} (s : History n) (i : Fin n) (b : Bool) :
    descendantCount (addCell s i b) n = 1 := by
  have hf (j : Fin n) : n ∉ s.path j := fun h => (Nat.lt_irrefl _) (s.pathBound _ _ h)
  unfold descendantCount
  rw [Fin.sum_univ_castSucc]
  simp [addCell,hf]

def risingTwo (k : ℕ) : ℝ := k*(k+1:ℝ)

/-- Average the rising second factorial moment by counting actual parent
choices inside and outside the subtree. The mutation mark is immaterial. -/
theorem descendant_next {n v : ℕ} (hv : v<n) (p : ℝ) (s : History n) :
    fullBirth p s (fun t => risingTwo (descendantCount t v)) =
      (((n:ℝ)+2)/n)*risingTwo (descendantCount s v) := by
  let r := descendantCount s v
  have hg (i : Fin n) :
      risingTwo (descendantCount s v + (if v ∈ s.path i then 1 else 0)) =
      risingTwo r + (if v ∈ s.path i then (1:ℝ) else 0)*(2*((r:ℝ)+1)) := by
    by_cases h : v ∈ s.path i
    · simp [h,r,risingTwo]
      ring
    · simp [h,r,risingTwo]
  have hc : (∑ i, if v ∈ s.path i then (1:ℝ) else 0) = r := by
    simp [r,descendantCount,Nat.cast_sum,Nat.cast_ite]
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  simp only [fullBirth,descendantCount_existing hv,hg,sum_add_distrib,← sum_mul,hc,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  change _ = (((n:ℝ)+2)/n)*risingTwo r
  unfold risingTwo
  field_simp [hn]
  ring

/-- For label i (zero-based), N=i+k+1 cells: E[R_i(R_i+1)]
equals 2 N(N+1)/((i+1)(i+2)), including k=0. -/
theorem descendant_rising_moment (p : ℝ) (i k : ℕ) :
    pathMean p (i+k) (fun s => risingTwo (descendantCount s i)) =
      2*((i:ℝ)+k+1)*((i:ℝ)+k+2)/(((i:ℝ)+1)*((i:ℝ)+2)) := by
  induction k with
  | zero =>
    have hi : pathMean p i (fun s => risingTwo (descendantCount s i)) = 2 := by
      cases i with
      | zero => norm_num [pathMean,founder,descendantCount,risingTwo]
      | succ i =>
        simp only [pathMean,fullBirth,descendantCount_new,risingTwo,Nat.cast_one,one_mul,
          sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
        rw [pathMean_const]
        field_simp
        ring
    simp only [Nat.add_zero,Nat.cast_zero,add_zero,hi]
    field_simp
    ring
  | succ k ih =>
    have hj : i < i+k+1 := by omega
    simp only [Nat.add_succ, pathMean,descendant_next hj, pathMean_scale, Nat.cast_succ, Nat.cast_add]
    change _ * pathMean p (i+k) (fun s => risingTwo (descendantCount s i)) = _
    rw [ih]
    field_simp
    ring

end Research.Evolution
end
