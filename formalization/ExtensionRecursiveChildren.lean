import ExtensionRecursiveMoments

/-! Strict clone ancestors and directly marked births on the labelled recursive tree.
All expectations below use the actual parent and mark choices in `pathMean`. -/
noncomputable section
namespace Research.Evolution
open Finset

/-- Invariants of the birth-order labelling on histories in the support of the law. -/
structure OrderedHistory {n} (s : History n) : Prop where
  rootUnmarked : 0 ∉ s.marks
  rootAncestor : ∀ i, 0 ∈ s.path i
  selfAncestor : ∀ i, i.val ∈ s.path i
  ancestorLe : ∀ i k, k ∈ s.path i → k ≤ i.val

theorem founder_ordered : OrderedHistory founder := by
  constructor
  · simp [founder]
  · simp [founder]
  · intro i; have h := i.isLt; simp [founder, show i.val = 0 by omega]
  · intro i k hk
    have he : k=0 := by simpa [founder] using hk
    exact he.le.trans (Nat.zero_le _)

theorem addCell_ordered {n} {s : History n} (hs : OrderedHistory s) (i : Fin n) (b : Bool) :
    OrderedHistory (addCell s i b) := by
  have hn : n ≠ 0 := by have := i.isLt;omega
  constructor
  · cases b <;> simp [addCell,hs.rootUnmarked,Ne.symm hn]
  · intro j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp [addCell, hs.rootAncestor i]
    · simpa [addCell] using hs.rootAncestor k
  · intro j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp [addCell]
    · simpa [addCell] using hs.selfAncestor k
  · intro j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · intro a ha
      simp only [addCell,Fin.lastCases_last,mem_insert] at ha
      rcases ha with rfl|ha
      · rfl
      · exact (s.pathBound _ _ ha).le
    · intro a ha
      exact hs.ancestorLe _ _ (by simpa [addCell] using ha)

theorem pathMean_congr_ordered (p : ℝ) (n : ℕ) (f g : History (n+1) → ℝ)
    (h : ∀ s, OrderedHistory s → f s = g s) : pathMean p n f = pathMean p n g := by
  induction n with
  | zero => exact h _ founder_ordered
  | succ n ih =>
    apply ih
    intro s hs
    unfold fullBirth
    simp only [h _ (addCell_ordered hs _ _)]

theorem pathMean_mono_ordered {p : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1)
    (n : ℕ) (f g : History (n+1) → ℝ) (h : ∀ s, OrderedHistory s → f s ≤ g s) :
    pathMean p n f ≤ pathMean p n g := by
  induction n with
  | zero => exact h _ founder_ordered
  | succ n ih =>
    apply ih
    intro s hs
    unfold fullBirth
    apply add_le_add <;> apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _) <;>
      apply mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => h _ (addCell_ordered hs _ _)))
    · linarith
    · exact hp

/-- On a path containing any marks, remove its last clone and add the founder. -/
def strictCloneAncestors {n} (s : History n) (i : Fin n) : Finset ℕ :=
  let t := s.path i ∩ s.marks
  if h : t.Nonempty then insert 0 (t.erase (t.max' h)) else ∅

theorem strictCloneAncestors_card {n} {s : History n} (hs : OrderedHistory s) (i : Fin n) :
    (strictCloneAncestors s i).card = markedDepth s i := by
  unfold strictCloneAncestors markedDepth
  dsimp only
  split_ifs with h
  · rw [card_insert_of_not_mem, card_erase_of_mem (max'_mem _ _)]
    · have := Finset.card_pos.mpr h;omega
    · intro hm
      exact hs.rootUnmarked (mem_inter.mp (mem_of_mem_erase hm)).2
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]

theorem strictCloneAncestors_subset {n} {s : History n} (hs : OrderedHistory s) (i : Fin n) :
    strictCloneAncestors s i ⊆ s.path i := by
  unfold strictCloneAncestors
  dsimp only
  split_ifs with h
  · intro v hv
    rcases mem_insert.mp hv with rfl|hv
    · exact hs.rootAncestor i
    · exact (mem_inter.mp (mem_of_mem_erase hv)).1
  · exact empty_subset _

/-- Cell mass strictly below clone v, zero on labels which never founded a clone. -/
def belowClone {n} (s : History n) (v : ℕ) : ℕ :=
  ∑ i, if v ∈ strictCloneAncestors s i then 1 else 0

theorem belowClone_le_descendant {n} {s : History n} (hs : OrderedHistory s) (v : ℕ) :
    belowClone s v ≤ descendantCount s v := by
  apply sum_le_sum
  intro i _
  by_cases h : v ∈ strictCloneAncestors s i
  · simp [h,strictCloneAncestors_subset hs i h]
  · simp [h]

def cloneDenominator {n} (s : History n) : ℕ := ∑ v ∈ range n, belowClone s v

theorem cloneDenominator_depths {n} {s : History n} (hs : OrderedHistory s) :
    cloneDenominator s = ∑ i, markedDepth s i := by
  unfold cloneDenominator belowClone
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← strictCloneAncestors_card hs i]
  have ht : strictCloneAncestors s i ⊆ range n := by
    intro v hv; exact mem_range.mpr (s.pathBound _ _ (strictCloneAncestors_subset hs i hv))
  simp only [sum_boole]
  rw [filter_mem_eq_inter,inter_eq_right.mpr ht]
  rfl

/-- Equation (1) with the denominator written as a sum over clone rows. -/
theorem cloneDenominator_concentration {p : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1) (n : ℕ) (hn : 0<n) :
    pathMean p n (fun s => ((cloneDenominator s : ℝ)/((n+1:ℝ)*Real.log (n+1:ℝ)) - p)^2) ≤
      p/Real.log (n+1:ℝ) + (p/Real.log (n+1:ℝ))^2 := by
  refine le_trans (le_of_eq (pathMean_congr_ordered p n _ _ ?_)) (normalized_marked_depth_concentration hp h1 n hn)
  intro s hs
  simp [cloneDenominator_depths hs,cellSum]

/-- Parent in the cell tree, chosen by birth order on strict ancestors. -/
def cellParent {n} (s : History n) (i : Fin n) : ℕ := ((s.path i).erase i.val).sup id

/-- Parent in the clone tree for each marked newborn, defaulting to the founder. -/
def cloneParent {n} (s : History n) (i : Fin n) : ℕ := (((s.path i).erase i.val) ∩ s.marks).sup id

def directMarkedCount {n} (s : History n) (v : ℕ) : ℕ :=
  ∑ j, if j.val ∈ s.marks ∧ v < j.val ∧ cellParent s j = v then 1 else 0

def cloneDegree {n} (s : History n) (v : ℕ) : ℕ :=
  ∑ j, if j.val ∈ s.marks ∧ v < j.val ∧ cloneParent s j = v then 1 else 0

private theorem parent_match {n} {s : History n} (hs : OrderedHistory s) (j : Fin n) (v : ℕ)
    (hf : v = 0 ∨ v ∈ s.marks) (hp : cellParent s j = v) : cloneParent s j = v := by
  let t := (s.path j).erase j.val
  have hd : t.sup id = v := hp
  have hle : (t ∩ s.marks).sup id ≤ t.sup id :=
    sup_mono inter_subset_left
  change (t ∩ s.marks).sup id = v
  apply le_antisymm (hle.trans hd.le)
  rcases hf with rfl|hv
  · exact Nat.zero_le _
  · have hv0 : v ≠ 0 := by rintro rfl;exact hs.rootUnmarked hv
    have hex : t.Nonempty := by
      by_contra! he; rw [not_nonempty_iff_eq_empty.mp he] at hd; simp_all
    have hm : t.max' hex = v := by
      rw [← hd]
      apply le_antisymm (le_sup (f := id) (max'_mem t hex))
      exact Finset.sup_le (fun k hk => le_max' t k hk)
    exact le_sup (f := id) (mem_inter.mpr ⟨hm ▸ max'_mem t hex,hv⟩)

theorem directMarked_le_cloneDegree {n} {s : History n} (hs : OrderedHistory s) (v : ℕ)
    (hv : v = 0 ∨ v ∈ s.marks) : directMarkedCount s v ≤ cloneDegree s v := by
  apply sum_le_sum
  intro j _
  by_cases h : j.val ∈ s.marks ∧ v < j.val ∧ cellParent s j = v
  · simp [h,h.1,h.2.1,parent_match hs _ _ hv h.2.2]
  · simp [h]

/-- Deterministic first inequality of (3), including all nonfounding labels. -/
theorem lowDegree_le_direct {n} {s : History n} (hs : OrderedHistory s) (K : ℕ) :
    (∑ v ∈ range n, if cloneDegree s v < K then belowClone s v else 0) ≤
      ∑ v ∈ range n, if directMarkedCount s v < K then descendantCount s v else 0 := by
  apply sum_le_sum
  intro v _
  by_cases hv : v=0 ∨ v∈s.marks
  · by_cases hd : cloneDegree s v < K
    · simp [hd,lt_of_le_of_lt (directMarked_le_cloneDegree hs v hv) hd,belowClone_le_descendant hs v]
    · simp [hd]
  · have hn (j : Fin n) : v ∉ strictCloneAncestors s j := by
      unfold strictCloneAncestors
      dsimp only
      split_ifs with h
      · intro hm
        rcases mem_insert.mp hm with h|h
        · exact hv (.inl h)
        · exact hv (.inr (mem_inter.mp (mem_of_mem_erase h)).2)
      · simp
    simp [belowClone,hn]

theorem cellParent_new {n} {s : History n} (hs : OrderedHistory s) (i : Fin n) (b : Bool) :
    cellParent (addCell s i b) (Fin.last n) = i.val := by
  have hf : n ∉ s.path i := fun h => (Nat.lt_irrefl _) (s.pathBound _ _ h)
  simp only [cellParent,addCell,Fin.lastCases_last,Fin.val_last,erase_insert hf]
  exact le_antisymm (Finset.sup_le (fun k hk => hs.ancestorLe i k hk)) (le_sup (f:=id) (hs.selfAncestor i))

theorem directMarked_step {n} {s : History n} (hs : OrderedHistory s) (i : Fin n)
    (b : Bool) (v : ℕ) (hv : v < n) :
    directMarkedCount (addCell s i b) v = directMarkedCount s v + (if b = true ∧ i.val = v then 1 else 0) := by
  unfold directMarkedCount
  rw [Fin.sum_univ_castSucc]
  have hc (j : Fin n) : cellParent (addCell s i b) j.castSucc = cellParent s j := by simp [cellParent,addCell]
  have hf (j : Fin n) : j.val ≠ n := j.isLt.ne
  have fn : n ∉ s.marks := fun h => (Nat.lt_irrefl _) (s.markBound _ h)
  simp only [cellParent_new hs,hc]
  cases b <;> simp [addCell,fn,hf,hv]

theorem directMarked_newest {n} (s : History (n+1)) :
    directMarkedCount s n = 0 := by
  have h (j : Fin (n+1)) : ¬n < j.val := by have := j.isLt;omega
  simp [directMarkedCount,h]

theorem directMarked_pgf_birth {n} {s : History n} (hs : OrderedHistory s)
    (p z : ℝ) (v : ℕ) (hv : v<n) :
    fullBirth p s (fun u => z ^ directMarkedCount u v) =
      (1+p*(z-1)/n)*z^directMarkedCount s v := by
  let a := z ^ directMarkedCount s v
  let target : Fin n := ⟨v,hv⟩
  have hb (j : Fin n) : z^(directMarkedCount s v + (if j.val = v then 1 else 0)) =
      a + (if j = target then (z-1)*a else 0) := by
    by_cases ht : j = target
    · have he : j.val=v := congrArg Fin.val ht
      simp [ht, he, target, a, pow_succ];ring
    · have he : j.val ≠ v := fun he => ht (Fin.ext he)
      simp [ht,he,a]
  simp only [fullBirth,directMarked_step hs _ _ _ hv, Bool.false_eq_true,false_and,
    true_and,↓reduceIte,add_zero,hb,sum_add_distrib,sum_ite_eq',mem_univ,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  change (1-p)*(n*a)/n+p*(n*a+(z-1)*a)/n = (1+p*(z-1)/n)*a
  field_simp [hn]
  ring

/-- PGF of the number of directly marked children of the fixed label i. Its
factors are the Bernoulli PGFs with parameters p/(i+1),...,p/(i+k). -/
theorem directMarked_pgf (p z : ℝ) (i k : ℕ) :
    pathMean p (i+k) (fun s => z^directMarkedCount s i) =
      ∏ j ∈ range k, (1+p*(z-1)/((i:ℝ)+j+1)) := by
  induction k with
  | zero => simp [directMarked_newest,pathMean_const]
  | succ k ih =>
    rw [prod_range_succ, Nat.add_succ, pathMean]
    have hlt : i < i+k+1 := by omega
    calc
      _ = pathMean p (i+k) (fun s => (1+p*(z-1)/((i:ℝ)+k+1))*z^directMarkedCount s i) := by
        apply pathMean_congr_ordered
        intro s hs
        simpa only [Nat.cast_succ,Nat.cast_add] using directMarked_pgf_birth hs p z i hlt
      _ = _ := by rw [pathMean_scale,ih,mul_comm]

/-- The joint weight retains the dependence between subtree size and direct children. -/
def tiltedRow {n} (s : History n) (z : ℝ) (v : ℕ) : ℝ :=
  (descendantCount s v : ℝ)*z^directMarkedCount s v

def tiltedTotal {n} (s : History n) (z : ℝ) : ℝ := ∑ v ∈ range n, tiltedRow s z v

private theorem tilted_birth_row {n} {s : History n} (hs : OrderedHistory s)
    {p z : ℝ} (hp : 0≤p) (hz : 0≤z) (hz1 : z≤1) (v : ℕ) (hv : v<n) :
    fullBirth p s (fun t => tiltedRow t z v) ≤
      (1+(1-p*(1-z))/n)*tiltedRow s z v := by
  let r : ℝ := descendantCount s v
  let a := z^directMarkedCount s v
  let target : Fin n := ⟨v,hv⟩
  let gain (j : Fin n) : ℝ := if v ∈ s.path j then 1 else 0
  have hg (j) : 0 ≤ gain j := by dsimp [gain];positivity
  have ha : 0 ≤ a := pow_nonneg hz _
  have hg' : (∑ j, gain j) = r := by simp [r,gain,descendantCount,Nat.cast_sum,Nat.cast_ite]
  have hb (j : Fin n) (b : Bool) : tiltedRow (addCell s j b) z v =
      (r+gain j)*z^(directMarkedCount s v+(if b=true ∧ j.val=v then 1 else 0)) := by
    simp [tiltedRow, descendantCount_existing hv, directMarked_step hs j b v hv,r,gain,Nat.cast_ite]
  have hfalse (j : Fin n) : tiltedRow (addCell s j false) z v = r*a+gain j*a := by
    simp [hb,a,add_mul]
  have htrue (j : Fin n) : tiltedRow (addCell s j true) z v ≤
      r*a+gain j*a+(if j=target then (z-1)*(r*a) else 0) := by
    by_cases hj : j=target
    · have ht : j.val=v := congrArg Fin.val hj
      simp only [hb, Bool.true_eq, true_and,ht, ↓reduceIte,pow_succ,hj,show target.val=v from rfl,↓reduceIte,pow_succ]
      change (r+gain target)*(a*z) ≤ _
      have hh := mul_nonneg (mul_nonneg (hg target) ha) (sub_nonneg.mpr hz1)
      nlinarith only [hh]
    · have ht : j.val ≠ v := fun h => hj (Fin.ext h)
      simp [hb, ht,hj,a,add_mul]
  have hn : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  unfold fullBirth
  rw [show (∑ i, tiltedRow (addCell s i false) z v) = ∑ j, (r*a+gain j*a) by simp_rw [hfalse]]
  calc
    _ ≤ (1-p)*(∑ j,(r*a+gain j*a))/n+
        p*(∑ j : Fin n,(r*a+gain j*a+(if j=target then (z-1)*(r*a) else 0)))/n :=
      add_le_add_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (sum_le_sum (fun j _ => htrue j)) hp) hn.le) _
    _ = _ := by
      simp only [sum_add_distrib,←sum_mul,hg',sum_ite_eq',mem_univ,↓reduceIte,
        sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      change _ = (1+(1-p*(1-z))/n)*(r*a)
      field_simp [hn.ne']
      ring

private theorem fullBirth_finSum {n} {α : Type*} (p : ℝ) (s : History n) (S : Finset α)
    (f : α → History (n+1) → ℝ) :
    fullBirth p s (fun t => ∑ v ∈ S, f v t) = ∑ v ∈ S, fullBirth p s (f v) := by
  simp only [fullBirth,sum_comm (s:=univ) (t:=S),sum_add_distrib,←sum_div,←mul_sum]

private theorem tilted_birth_total {n} {s : History n} (hs : OrderedHistory s)
    {p z : ℝ} (hp : 0≤p) (hz : 0≤z) (hz1 : z≤1) (hn : 0<n) :
    fullBirth p s (fun t => tiltedTotal t z) ≤ (1+(1-p*(1-z))/n)*tiltedTotal s z + 1 := by
  have hf (i : Fin n) (b : Bool) : tiltedRow (addCell s i b) z n = 1 := by
    simp [tiltedRow,descendantCount_new,directMarked_newest]
  have hconst : fullBirth p s (fun t => tiltedRow t z n)=1 := by
    simpa only [fullBirth,hf] using fullBirth_const hn p 1 s
  have he (f g : History (n+1)→ℝ) : fullBirth p s (fun t => f t + g t) =
      fullBirth p s f + fullBirth p s g := by
    simp only [fullBirth,sum_add_distrib];ring
  unfold tiltedTotal
  simp only [sum_range_succ,he,hconst]
  rw [fullBirth_finSum, mul_sum]
  exact add_le_add_right (sum_le_sum (fun i hi => tilted_birth_row hs hp hz hz1 i (mem_range.mp hi))) _

/-- Uniform estimate for the joint exponential tilt at every population size. -/
theorem tiltedTotal_expectation {p z : ℝ} (hp : 0<p) (hp1 : p≤1) (hz : 0≤z) (hz1 : z<1) (n : ℕ) :
    pathMean p n (fun s => tiltedTotal s z) ≤ (n+1:ℝ)/(p*(1-z)) := by
  let c := p*(1-z)
  have hc : 0<c := mul_pos hp (sub_pos.mpr hz1)
  have hc1 : c≤1 := (mul_le_mul hp1 (by linarith : 1-z ≤ 1) (by linarith) (by norm_num)).trans_eq (by ring)
  change _ ≤ (n+1:ℝ)/c
  induction n with
  | zero =>
    simp [pathMean,tiltedTotal,tiltedRow,descendantCount,directMarkedCount,founder]
    simpa only [one_div] using (one_le_div hc).mpr hc1
  | succ n ih =>
    let A := 1+(1-c)/(n+1:ℝ)
    have hn : 0<(n+1:ℝ) := by positivity
    have hA : 0≤A := by dsimp [A];exact add_nonneg zero_le_one (div_nonneg (sub_nonneg.mpr hc1) hn.le)
    rw [pathMean]
    calc
      _ ≤ pathMean p n (fun s => A*tiltedTotal s z+1) := by
        apply pathMean_mono_ordered hp.le hp1
        intro s hs
        simpa only [Nat.cast_succ,A,c] using tilted_birth_total hs hp.le hz hz1.le (Nat.succ_pos _)
      _ = A*pathMean p n (fun s => tiltedTotal s z)+1 := by
        simpa only [one_mul, pathMean_const] using pathMean_linear p A 1 n (fun s => tiltedTotal s z) (fun _ => 1)
      _ ≤ A*((n+1:ℝ)/c)+1 := by linarith only [mul_le_mul_of_nonneg_left ih hA]
      _ = _ := by dsimp [A];push_cast;field_simp [hn.ne',hc.ne']; ring

/-- Low-degree part of (3) with the explicit constant 4/p. Bernoulli's
inequality at z=1-1/(2K) dispenses with the harmonic-sum cutoff. -/
theorem lowDegree_weight_bound {p : ℝ} (hp : 0<p) (hp1 : p≤1) (n K : ℕ) (hK : 0<K) :
    pathMean p n (fun s => ((∑ v ∈ range (n+1), if cloneDegree s v < K then belowClone s v else 0 : ℕ) : ℝ)) ≤
      4*(n+1:ℝ)*K/p := by
  let z := 1-1/(2*(K:ℝ))
  have hkr : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hk0 : 0<(K:ℝ) := by linarith
  have hz : 0≤z := by dsimp [z];rw [sub_nonneg,div_le_iff₀ (by positivity)];linarith
  have hz1 : z<1 := by
    dsimp [z]
    exact sub_lt_self _ (by positivity)
  have hpow : 1/2 ≤ z^K := by
    have he := one_add_mul_sub_le_pow (by linarith : -1≤z) K
    have heq : 1+(K:ℝ)*(z-1) = 1/2 := by dsimp [z];field_simp;ring
    exact heq ▸ he
  calc
    _ ≤ pathMean p n (fun s => 2*tiltedTotal s z) := by
      apply pathMean_mono_ordered hp.le hp1
      intro s hs
      have he := lowDegree_le_direct hs K
      apply le_trans (Nat.cast_le.mpr he)
      rw [Nat.cast_sum,tiltedTotal,mul_sum]
      apply sum_le_sum
      intro v _
      by_cases h : directMarkedCount s v < K
      · simp only [h,↓reduceIte,tiltedRow]
        have hh := pow_le_pow_of_le_one hz hz1.le h.le
        have hb : 1≤2*z^directMarkedCount s v := by linarith
        nlinarith only [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (descendantCount s v))]
      · simp only [h,↓reduceIte,Nat.cast_zero,tiltedRow]
        positivity
    _ = 2*pathMean p n (fun s => tiltedTotal s z) := pathMean_scale _ _ _ _
    _ ≤ 2*((n+1:ℝ)/(p*(1-z))) := by linarith only [tiltedTotal_expectation hp hp1 hz hz1 n]
    _ = _ := by dsimp [z]; field_simp [hp.ne',hk0.ne'];ring

end Research.Evolution
end
