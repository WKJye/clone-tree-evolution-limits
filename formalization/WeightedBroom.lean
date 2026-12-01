import Broom.Tree
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.List.Sort
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! A broom is represented in root-to-head order. The first `t` leaves are on
the binary handle; all remaining leaves form the terminal star. Weights are
strictly positive reals, including repeated weights. -/
noncomputable section
open Real Set
namespace WeightedBroom

abbrev Weight := {x : ℝ // 0 < x}
def h (x : ℝ) := x * Real.log x
def mass (l : List Weight) : ℝ := (l.map Subtype.val).sum
def leavesH (l : List Weight) : ℝ := (l.map (fun w => h w.val)).sum
def ent (l : List Weight) : ℝ := h (mass l) - leavesH l

@[simp] theorem mass_nil : mass [] = 0 := rfl
@[simp] theorem mass_cons (a : Weight) (l : List Weight) :
    mass (a::l) = a.val + mass l := rfl
@[simp] theorem leavesH_nil : leavesH [] = 0 := rfl
@[simp] theorem leavesH_cons (a : Weight) (l : List Weight) :
    leavesH (a::l) = h a.val + leavesH l := rfl
@[simp] theorem ent_nil : ent [] = 0 := by simp [ent, h]

theorem mass_nonneg (l : List Weight) : 0 ≤ mass l := by
  induction l with
  | nil => simp
  | cons a l ih => exact add_nonneg a.property.le ih

theorem mass_pos_of_ne_nil {l : List Weight} (hl : l ≠ []) : 0 < mass l := by
  cases l with
  | nil => contradiction
  | cons a l => exact add_pos_of_pos_of_nonneg a.property (mass_nonneg l)

theorem gain_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 < h (x+y) - h x - h y := by
  have a := mul_lt_mul_of_pos_left
    (Real.strictMonoOn_log hx (add_pos hx hy) (by linarith : x < x+y)) hx
  have b := mul_lt_mul_of_pos_left
    (Real.strictMonoOn_log hy (add_pos hx hy) (by linarith : y < x+y)) hy
  unfold h
  nlinarith

theorem gain_nonneg {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    0 ≤ h (x+y) - h x - h y := by
  rcases hy.eq_or_lt with e | e
  · subst y; simp [h]
  · exact (gain_pos hx e).le

theorem ent_step (a : Weight) (l : List Weight) :
    ent (a::l) = ent l + (h (a.val + mass l) - h a.val - h (mass l)) := by
  simp [ent]; ring

theorem ent_tail_le (a : Weight) (l : List Weight) : ent l ≤ ent (a::l) := by
  rw [ent_step]; linarith [gain_nonneg a.property (mass_nonneg l)]

theorem ent_nonneg (l : List Weight) : 0 ≤ ent l := by
  induction l with
  | nil => simp
  | cons a l ih => exact ih.trans (ent_tail_le a l)

theorem ent_pos {l : List Weight} (hl : 2 ≤ l.length) : 0 < ent l := by
  cases l with
  | nil => simp at hl
  | cons a l =>
    have hn : l ≠ [] := by rintro rfl; simp at hl
    rw [ent_step]
    exact add_pos_of_nonneg_of_pos (ent_nonneg l) (gain_pos a.property (mass_pos_of_ne_nil hn))

theorem ent_drop_le (t : ℕ) (l : List Weight) : ent (l.drop t) ≤ ent l := by
  induction t generalizing l with
  | zero => simp
  | succ t ih =>
    cases l with
    | nil => simp
    | cons a l => exact (ih l).trans (ent_tail_le a l)

theorem shift_mono (b : ℝ) (hb : 0 ≤ b) :
    MonotoneOn (fun x => h (x+b) - h x) (Ioi 0) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => (Real.log (x+b)+1)-(Real.log x+1)) (convex_Ioi _)
  · exact ((Real.continuous_mul_log.comp (continuous_id.add continuous_const)).sub Real.continuous_mul_log).continuousOn
  · intro x hx
    rw [interior_Ioi] at hx
    have x0 : 0 < x := hx
    have z0 : 0 < x+b := by linarith
    have der : HasDerivAt (fun y : ℝ => h (y+b)-h y)
        ((Real.log (x+b)+1)-(Real.log x+1)) x := by
      simpa [h, add_comm] using (((Real.hasDerivAt_mul_log z0.ne').comp x
        ((hasDerivAt_id x).add_const b)).sub (Real.hasDerivAt_mul_log x0.ne'))
    exact der.hasDerivWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    have x0 : 0 < x := hx
    linarith [Real.log_le_log x0 (show x ≤ x+b by linarith)]

theorem head_exchange {a b : Weight} (hba : b ≤ a) (l : List Weight) :
    ent (b::l) ≤ ent (a::l) := by
  have q := shift_mono _ (mass_nonneg l) b.property a.property hba
  simpa only [ent, mass_cons, leavesH_cons] using (by
    dsimp only at q; linarith : h (b.val+mass l)-(h b.val+leavesH l) ≤
    h (a.val+mass l)-(h a.val+leavesH l))

inductive SortSteps : List Weight → List Weight → Prop
  | refl (l) : SortSteps l l
  | keep (a) {l v} : SortSteps l v → SortSteps (a::l) (a::v)
  | swap {a b} (hba : b ≤ a) (l) : SortSteps (a::b::l) (b::a::l)
  | trans {u v w} : SortSteps u v → SortSteps v w → SortSteps u w

theorem SortSteps.perm {u v} (q : SortSteps u v) : u.Perm v := by
  induction q with
  | refl => exact .refl _
  | keep _ _ ih => exact ih.cons _
  | swap => exact .swap _ _ _
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem mass_perm {u v : List Weight} (q : u.Perm v) : mass u = mass v :=
  (q.map Subtype.val).sum_eq

theorem ent_perm {u v : List Weight} (q : u.Perm v) : ent u = ent v := by
  unfold ent leavesH; rw [mass_perm q, (q.map _).sum_eq]

theorem SortSteps.head {u v} (q : SortSteps u v) (t : ℕ) :
    ent (u.drop t) ≤ ent (v.drop t) := by
  induction q generalizing t with
  | refl => exact le_rfl
  | keep a q ih =>
    cases t with
    | zero => exact (ent_perm (q.perm.cons a)).le
    | succ t => exact ih t
  | swap hba l =>
    cases t with
    | zero => exact (ent_perm (.swap _ _ _)).le
    | succ t =>
      cases t with
      | zero => exact head_exchange hba l
      | succ t => exact le_rfl
  | trans _ _ ih₁ ih₂ => exact (ih₁ t).trans (ih₂ t)

/-- Sum of subtree weights over the internal vertices. -/
def den : ℕ → List Weight → ℝ
  | 0, l => mass l
  | _ + 1, [] => 0
  | t + 1, a::l => mass (a::l) + den t l

theorem den_nonneg (t : ℕ) (l : List Weight) : 0 ≤ den t l := by
  induction t generalizing l with
  | zero => exact mass_nonneg l
  | succ t ih => cases l with
    | nil => exact le_rfl
    | cons a l => exact add_nonneg (mass_nonneg _) (ih l)

theorem den_pos (t : ℕ) {l : List Weight} (hl : l ≠ []) : 0 < den t l := by
  cases t with
  | zero => exact mass_pos_of_ne_nil hl
  | succ t => cases l with
    | nil => contradiction
    | cons a l => exact add_pos_of_pos_of_nonneg (mass_pos_of_ne_nil (by simp)) (den_nonneg t l)

theorem SortSteps.den {u v} (q : SortSteps u v) (t : ℕ) : den t u ≤ den t v := by
  induction q generalizing t with
  | refl => exact le_rfl
  | keep a q ih =>
    cases t with
    | zero => exact (mass_perm (q.perm.cons a)).le
    | succ t => exact add_le_add (mass_perm (q.perm.cons a)).le (ih t)
  | @swap a b hba l =>
    have eqmass := mass_perm (List.Perm.swap b a l)
    have small : mass (b::l) ≤ mass (a::l) := by
      simp only [mass_cons]; exact add_le_add_right (show b.val ≤ a.val from hba) _
    cases t with
    | zero => exact eqmass.le
    | succ t =>
      rw [WeightedBroom.den, WeightedBroom.den, eqmass]
      apply add_le_add_left
      cases t with
      | zero => exact small
      | succ t => exact add_le_add_right small _
  | trans _ _ ih₁ ih₂ => exact (ih₁ t).trans (ih₂ t)

theorem insert_steps (a : Weight) (l : List Weight) :
    SortSteps (a::l) (l.orderedInsert (· ≤ ·) a) := by
  induction l with
  | nil => exact .refl _
  | cons b l ih =>
    by_cases hab : a ≤ b
    · rw [List.orderedInsert_of_le _ _ hab]; exact .refl _
    · rw [List.orderedInsert, if_neg hab]
      exact .trans (.swap (le_of_not_ge hab) l) (.keep b ih)

theorem sort_steps (l : List Weight) : SortSteps l (l.insertionSort (· ≤ ·)) := by
  induction l with
  | nil => exact .refl _
  | cons a l ih => exact .trans (.keep a ih) (insert_steps a _)

/-- Entropy numerator from the binary handle and a k-way star. -/
def num (k : ℕ) (t : ℕ) (l : List Weight) : ℝ :=
  (ent l - ent (l.drop t)) / Real.log 2 + ent (l.drop t) / Real.log k

def score (k t : ℕ) (l : List Weight) : ℝ := num k t l / den t l

theorem num_nonneg {k : ℕ} (hk : 2 ≤ k) (t : ℕ) (l : List Weight) : 0 ≤ num k t l := by
  have logk : 0 < Real.log (k:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < k by omega))
  exact add_nonneg (div_nonneg (sub_nonneg.mpr (ent_drop_le _ _)) (Real.log_pos (by norm_num)).le)
    (div_nonneg (ent_nonneg _) logk.le)

theorem SortSteps.num {u v} (q : SortSteps u v) {k : ℕ} (hk : 2 ≤ k) (t : ℕ) :
    num k t v ≤ num k t u := by
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have lk : Real.log 2 ≤ Real.log (k:ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hk)
  have lk0 := l2.trans_le lk
  have z := mul_nonneg (sub_nonneg.mpr (q.head t))
    (sub_nonneg.mpr (one_div_le_one_div_of_le l2 lk))
  unfold WeightedBroom.num
  rw [ent_perm q.perm]
  simp only [div_eq_mul_inv, one_mul, one_div] at *
  linarith

theorem SortSteps.score {u v} (q : SortSteps u v) {k : ℕ} (hk : 2 ≤ k)
    (t : ℕ) (hu : u ≠ []) : score k t v ≤ score k t u := by
  have hv : v ≠ [] := by intro e; subst v; exact hu (List.Perm.eq_nil q.perm)
  apply (div_le_div_iff₀ (den_pos t hv) (den_pos t hu)).mpr
  exact (mul_le_mul_of_nonneg_right (q.num hk t) (den_nonneg _ _)).trans
    (mul_le_mul_of_nonneg_left (q.den t) (num_nonneg hk t u))

/-- For a fixed broom and any assignment of the same leaf weights, sorting
root-to-head minimizes J¹. The last k leaves of the sorted list are its head. -/
theorem sorted_globally_optimal {k t : ℕ} (hk : 2 ≤ k) {weights others : List Weight}
    (hn : weights.length = t + k) (perm : others.Perm weights) :
    score k t (weights.insertionSort (· ≤ ·)) ≤ score k t others := by
  have hn' : others ≠ [] := by intro e; subst others; have := perm.length_eq; simp at this; omega
  have hs := (sort_steps others).score hk t hn'
  have eqs : others.insertionSort (· ≤ ·) = weights.insertionSort (· ≤ ·) :=
    List.eq_of_perm_of_sorted ((List.perm_insertionSort _ others).trans (perm.trans (List.perm_insertionSort _ weights).symm))
      (List.sorted_insertionSort _ _) (List.sorted_insertionSort _ _)
  simpa [eqs] using hs


/-- Direct sum over the actual internal nodes. At a binary handle node the
children have masses a and mass l. At the star the arity is l.length. -/
def nodeNum : ℕ → List Weight → ℝ
  | 0, l => ent l / Real.log l.length
  | _+1, [] => 0
  | t+1, a::l =>
    (h (a.val+mass l)-h a.val-h (mass l)) / Real.log 2 + nodeNum t l

theorem telescope (t k : ℕ) (l : List Weight) (hlen : l.length = t+k) :
    nodeNum t l = num k t l := by
  induction t generalizing l with
  | zero =>
    simp [num, nodeNum, hlen]
  | succ t ih =>
    cases l with
    | nil => simp at hlen; omega
    | cons a l =>
      have zz : l.length = t+k := by simp only [List.length_cons] at hlen; omega
      rw [nodeNum, ih l zz, num, num, List.drop_succ_cons, ent_step]
      ring

theorem nodeScore_sorted_optimal {k t : ℕ} (hk : 2 ≤ k) {weights others : List Weight}
    (hn : weights.length = t+k) (perm : others.Perm weights) :
    nodeNum t (weights.insertionSort (· ≤ ·)) / den t (weights.insertionSort (· ≤ ·)) ≤
    nodeNum t others / den t others := by
  rw [telescope t k _ (by simpa using hn), telescope t k _ (perm.length_eq.trans hn)]
  exact sorted_globally_optimal hk hn perm

theorem num_pos {k t : ℕ} (hk : 2 ≤ k) {l : List Weight} (hl : l.length = t+k) :
    0 < num k t l := by
  have hlen : 2 ≤ (l.drop t).length := by rw [List.length_drop]; omega
  have logk : 0 < Real.log (k:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < k by omega))
  exact add_pos_of_nonneg_of_pos (div_nonneg (sub_nonneg.mpr (ent_drop_le _ _))
    (Real.log_pos (by norm_num)).le) (div_pos (ent_pos hlen) logk)

theorem SortSteps.prefix {u v} (q : SortSteps u v) (p : List Weight) :
    SortSteps (p++u) (p++v) := by
  induction p with
  | nil => exact q
  | cons a p ih => exact .keep a ih

theorem strict_swap_den {a b : Weight} (hba : b < a)
    (p l : List Weight) (t : ℕ) (ht : p.length < t) :
    den t (p++a::b::l) < den t (p++b::a::l) := by
  have hm : mass (a::b::l) = mass (b::a::l) := mass_perm (.swap _ _ _)
  have hb : mass (b::l) < mass (a::l) :=
    add_lt_add_right (show b.val < a.val from hba) _
  induction p generalizing t with
  | nil =>
    cases t with
    | zero => simp at ht
    | succ t =>
      simp only [List.nil_append, den, hm]
      cases t with
      | zero => simpa [den] using hb
      | succ t => simpa [den] using hb
  | cons x p ih =>
    cases t with
    | zero => omega
    | succ t =>
      have hq := ((SortSteps.swap hba.le l).prefix (x::p)).perm
      change mass ((x::p)++a::b::l) + den t (p++a::b::l) <
        mass ((x::p)++b::a::l) + den t (p++b::a::l)
      rw [mass_perm hq]
      exact add_lt_add_left (ih t (by simp at ht; omega)) _

/-- Any heavier leaf immediately before a lighter leaf on the handle can be
moved one level deeper to strictly improve the actual index. In particular a
single exceptional heavy leaf is never optimal on the handle of any broom. -/
theorem strict_swap_score {a b : Weight} (hba : b < a) (p l : List Weight)
    {k t : ℕ} (hk : 2 ≤ k) (ht : p.length < t)
    (hlen : (p++a::b::l).length = t+k) :
    score k t (p++b::a::l) < score k t (p++a::b::l) := by
  have q := (SortSteps.swap hba.le l).prefix p
  have hn : (p++a::b::l) ≠ [] := by simp
  have hn' : (p++b::a::l) ≠ [] := by simp
  exact (div_lt_div_iff₀ (den_pos t hn') (den_pos t hn)).mpr
    ((mul_le_mul_of_nonneg_right (q.num hk t) (den_nonneg _ _)).trans_lt
      (mul_lt_mul_of_pos_left (strict_swap_den hba p l t ht) (num_pos hk hlen)))


private theorem binary_gap {x : ℝ} (hx : 2 < x) :
    0 < x*Real.log 2-h x+h (x-1) := by
  let f := fun z : ℝ => z*Real.log 2 - h z + h (z-1)
  have hf : StrictMonoOn f (Ici 2) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · exact (((continuous_id.mul continuous_const).sub Real.continuous_mul_log).add
        (Real.continuous_mul_log.comp (continuous_id.sub continuous_const))).continuousOn
    · intro z hz
      rw [interior_Ici] at hz
      have hz' : 2 < z := hz
      have pos : 0 < z := by linarith
      have pos' : 0 < z-1 := by linarith
      have dtail : HasDerivAt (fun y : ℝ => h (y-1)) ((Real.log (z-1)+1)*1) z := by
        simpa [h, Function.comp_def] using (Real.hasDerivAt_mul_log pos'.ne').comp z
          ((hasDerivAt_id z).sub_const 1)
      have d : HasDerivAt f (1*Real.log 2-(Real.log z+1)+(Real.log (z-1)+1)*1) z :=
        ((((hasDerivAt_id z).mul_const _).sub
          (Real.hasDerivAt_mul_log pos.ne')).add dtail)
      rw [d.deriv]
      have hh : Real.log z < Real.log (2*(z-1)) :=
        Real.strictMonoOn_log pos (show 0 < 2*(z-1) by positivity) (by linarith)
      rw [Real.log_mul (by norm_num) pos'.ne'] at hh
      linarith
  have he : f 2 = 0 := by norm_num [f, h]
  have hh := hf (show (2:ℝ) ∈ Ici 2 by simp) hx.le hx
  rwa [he] at hh

private theorem length_mul_small (a : Weight) (l : List Weight) (ha : ∀ b ∈ l, a ≤ b) :
    (l.length:ℝ)*a.val ≤ mass l := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have h₁ : a.val ≤ b.val := ha b (by simp)
    have h₂ := ih (fun c hc => ha c (by simp [hc]))
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, mass_cons]
    linarith

private theorem den_step {t : ℕ} {a : Weight} {l : List Weight}
    (hn : l.length=t+2) (ha : ∀ b ∈ l, a ≤ b)
    (ih : mass l * Real.log ((t:ℝ)+2) ≤ den t l * Real.log 2) :
    mass (a::l)*Real.log ((t:ℝ)+3) < den (t+1) (a::l)*Real.log 2 := by
  let N : ℝ := (t:ℝ)+2
  have hp : 2 ≤ N := by dsimp [N]; linarith [Nat.cast_nonneg (α := ℝ) t]
  have hs : 0 < mass (a::l) := mass_pos_of_ne_nil (by simp)
  have hr : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have hi : mass l * Real.log N ≤ den t l * Real.log 2 := ih
  have avg := length_mul_small a l ha
  rw [hn] at avg
  push_cast at avg
  have avg' : N*mass (a::l) ≤ (N+1)*mass l := by
    dsimp [N]; linarith
  have gap := binary_gap (x := N+1) (by linarith)
  rw [show N+1-1=N by ring] at gap
  unfold h at gap
  have out : (N+1)*(mass (a::l)*Real.log (N+1)) <
      (N+1)*((mass (a::l)+den t l)*Real.log 2) := by
    nlinarith only [mul_le_mul_of_nonneg_right avg' hr, mul_pos hs gap,
      mul_le_mul_of_nonneg_left hi (show 0 ≤ N+1 by linarith)]
  have hn' : (t:ℝ)+3=N+1 := by dsimp [N]; ring
  rw [hn', den]
  exact (mul_lt_mul_left (show 0 < N+1 by linarith)).mp out

theorem caterpillar_depth_log {t : ℕ} {l : List Weight} (hn : l.length=t+2)
    (hs : l.Sorted (· ≤ ·)) :
    mass l * Real.log ((t:ℝ)+2) ≤ den t l * Real.log 2 ∧
    (0 < t → mass l * Real.log ((t:ℝ)+2) < den t l * Real.log 2) := by
  induction t generalizing l with
  | zero => simp [den]
  | succ t ih =>
    cases l with
    | nil => simp at hn
    | cons a l =>
      simp only [List.length_cons] at hn
      have hn' : l.length=t+2 := by omega
      have htail := ih hn' hs.of_cons
      have q := den_step hn' (List.pairwise_cons.mp hs).1 htail.1
      have eq : ((t+1:ℕ):ℝ)+2=(t:ℝ)+3 := by push_cast; ring
      rw [eq]
      exact ⟨q.le, fun _ => q⟩

/-- Every star on at least three positive leaves loses strictly to the binary
caterpillar with the same weight multiset sorted from the root to the head. -/
theorem star_beaten_by_sorted_caterpillar {l : List Weight} {t : ℕ}
    (hn : l.length=t+2) (ht : 0 < t) :
    nodeNum t (l.insertionSort (· ≤ ·)) / den t (l.insertionSort (· ≤ ·)) <
      nodeNum 0 l / den 0 l := by
  let v := l.insertionSort (· ≤ ·)
  have hp : v.Perm l := List.perm_insertionSort _ _
  have hv : v.length=t+2 := hp.length_eq.trans hn
  have hsorted : v.Sorted (· ≤ ·) := List.sorted_insertionSort _ _
  have d := (caterpillar_depth_log hv hsorted).2 ht
  have lpos : 0 < mass l := mass_pos_of_ne_nil (by intro e; subst l; simp at hn)
  have dv : 0 < den t v := den_pos t (by intro e; rw [e] at hv; simp at hv)
  have ll : 0 < Real.log ((t:ℝ)+2) := Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) t])
  have lt : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ep : 0 < ent l := ent_pos (by omega)
  change nodeNum t v / den t v < nodeNum 0 l / den 0 l
  rw [telescope t 2 v hv]
  change num 2 t v / den t v < (ent l / Real.log l.length) / mass l
  have eqnum : num 2 t v = ent l / Real.log 2 := by
    unfold num; norm_num; rw [ent_perm hp]; ring
  rw [eqnum, hn, Nat.cast_add, Nat.cast_ofNat, div_div, div_div]
  apply (div_lt_div_iff₀ (mul_pos lt dv) (mul_pos ll lpos)).mpr
  apply mul_lt_mul_of_pos_left _ ep
  rw [mass_perm hp] at d
  linarith

end WeightedBroom
