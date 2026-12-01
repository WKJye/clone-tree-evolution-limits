import ExtensionRecursiveChildren
import ExtensionMatching

/-! The actual Shannon score of the no-death clone tree, computed by labelled
rows of the marked recursive birth history. -/
namespace Research.Evolution
open Finset Real Filter ExtensionExtrema CloneTree
noncomputable section
open Classical

/-- Each ancestor's path is the prefix of the descendant's path up to its
birth label. This holds on the support of the recursive-parent process. -/
def PrefixHistory {n : ℕ} (s : History n) :=
  OrderedHistory s ∧ ∀ i j, j.val ∈ s.path i → ∀ k,
    k ∈ s.path j ↔ k ∈ s.path i ∧ k ≤ j.val

private theorem founder_prefix : PrefixHistory founder := by
  refine ⟨founder_ordered,?_⟩
  intro i j _ k
  have e : j.val = 0 := by omega
  simp [founder,e]

private theorem addCell_prefix {n} {s : History n} (H : PrefixHistory s) (u : Fin n) (b : Bool) :
    PrefixHistory (addCell s u b) := by
  refine ⟨addCell_ordered H.1 _ _,?_⟩
  intro i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · intro j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · intro _ k
      exact ⟨fun h => ⟨h,(addCell_ordered H.1 _ _).ancestorLe _ _ h⟩,And.left⟩
    · intro hj k
      have hj' : j.val ∈ s.path u := by
        simpa [addCell,show j.val ≠ n from j.isLt.ne] using hj
      simp only [addCell, Fin.lastCases_castSucc,Fin.coe_castSucc,Fin.lastCases_last,mem_insert]
      rw [H.2 u j hj' k]
      have := j.isLt
      constructor
      · rintro ⟨a,b⟩; exact ⟨Or.inr a,b⟩
      · rintro ⟨rfl | a,b⟩
        · omega
        · exact ⟨a,b⟩
  · intro j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · intro h
      have h' : n ∈ s.path i := by simpa [addCell] using h
      exact ((Nat.lt_irrefl n) (s.pathBound _ _ h')).elim
    · simp only [addCell,Fin.lastCases_castSucc,Fin.coe_castSucc]
      exact H.2 i j

private theorem pathMean_mono_prefix {p : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1) (n : ℕ)
    (f g : History (n+1) → ℝ) (h : ∀ s, PrefixHistory s → f s ≤ g s) :
    pathMean p n f ≤ pathMean p n g := by
  induction n with
  | zero => exact h _ founder_prefix
  | succ n ih =>
    apply ih
    intro s H
    unfold fullBirth
    apply add_le_add <;> apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _) <;>
      apply mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => h _ (addCell_prefix H _ _)))
    · linarith
    · exact hp

def childOf {n} (s : History n) (v : ℕ) (j : Fin n) :=
  j.val ∈ s.marks ∧ v < j.val ∧ cloneParent s j = v

private theorem marked_parent_le {n} {s : History n} (H : PrefixHistory s) (j : Fin n) :
    cloneParent s j ≤ j.val := by
  apply Finset.sup_le
  intro k hk
  exact H.1.ancestorLe j k (mem_of_mem_erase (mem_inter.mp hk).1)

private theorem ancestor_iff {n} {s : History n} (H : PrefixHistory s) (i : Fin n) (v : ℕ) :
    v ∈ strictCloneAncestors s i ↔
      (v=0 ∨ v∈s.path i ∩ s.marks) ∧ ∃ j∈s.path i ∩ s.marks, v<j := by
  let t := s.path i ∩ s.marks
  unfold strictCloneAncestors
  change v ∈ (if ht : t.Nonempty then insert 0 (t.erase (t.max' ht)) else ∅) ↔ _
  split_ifs with ht
  · have h0 : 0 ∉ t := fun h => H.1.rootUnmarked (mem_inter.mp h).2
    have hmax := t.max'_mem ht
    constructor
    · intro hv
      rcases mem_insert.mp hv with rfl | he
      · exact ⟨Or.inl rfl, t.max' ht, hmax, Nat.pos_of_ne_zero (fun e => h0 (e ▸ hmax))⟩
      · obtain ⟨hne,hm⟩ := mem_erase.mp he
        exact ⟨Or.inr hm,t.max' ht,hmax,lt_of_le_of_ne (le_max' t _ hm) hne⟩
    · rintro ⟨hv,j,hj,hl⟩
      rcases hv with rfl | hm
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_erase.mpr ⟨(hl.trans_le (le_max' t _ hj)).ne,hm⟩)
  · have he : s.path i ∩ s.marks = ∅ := not_nonempty_iff_eq_empty.mp ht
    simp [he]

private theorem parent_on_path {n} {s : History n} (H : PrefixHistory s) {i j : Fin n}
    (hj : j.val ∈ s.path i) (v : ℕ) :
    cloneParent s j = v ↔
      (v=0 ∨ (v ∈ s.path i ∩ s.marks ∧ v < j.val)) ∧
      (∀ k ∈ s.path i ∩ s.marks, k < j.val → k ≤ v) := by
  let t := (s.path j).erase j.val ∩ s.marks
  have ht (k) : k ∈ t ↔ k ∈ s.path i ∩ s.marks ∧ k < j.val := by
    simp only [t,mem_inter,mem_erase,H.2 i j hj k]
    constructor
    · rintro ⟨⟨hn,hi,hle⟩,hm⟩; exact ⟨⟨hi,hm⟩,lt_of_le_of_ne hle hn⟩
    · rintro ⟨⟨hi,hm⟩,hlt⟩; exact ⟨⟨hlt.ne,hi,hlt.le⟩,hm⟩
  change t.sup id = v ↔ _
  constructor
  · rintro rfl
    refine ⟨?_,fun k hk hl => le_sup (f:=id) ((ht k).2 ⟨hk,hl⟩)⟩
    by_cases h : t.Nonempty
    · have hmax : t.sup id = t.max' h :=
        (Finset.sup_le (fun k hk => le_max' t k hk)).antisymm (le_sup (f:=id) (max'_mem t h))
      exact Or.inr ((ht _).1 (hmax ▸ max'_mem t h))
    · rw [not_nonempty_iff_eq_empty.mp h]; simp
  · rintro ⟨hv,upper⟩
    apply le_antisymm (Finset.sup_le (fun k hk => upper k ((ht k).1 hk).1 ((ht k).1 hk).2))
    rcases hv with rfl | hv
    · exact Nat.zero_le _
    · exact le_sup (f:=id) ((ht v).2 hv)

/-- Every strict clone ancestor has exactly one next child on the actual
cell path; its birth label is the first subsequent marked label. -/
theorem unique_child_on_path {n} {s : History n} (H : PrefixHistory s) (i : Fin n) (v : ℕ) :
    (v ∈ strictCloneAncestors s i ↔ ∃ j, childOf s v j ∧ j.val ∈ s.path i) ∧
    (∀ j l, childOf s v j → j.val ∈ s.path i → childOf s v l → l.val ∈ s.path i → j = l) := by
  have uniq (j l : Fin n) (hc : childOf s v j) (hj : j.val ∈ s.path i)
      (hc' : childOf s v l) (hl : l.val ∈ s.path i) : j.val ≤ l.val := by
    by_contra! h
    have H' := ((parent_on_path H hj v).1 hc.2.2).2 l (mem_inter.mpr ⟨hl,hc'.1⟩) h
    exact (not_lt_of_ge H') hc'.2.1
  refine ⟨?_,fun j l c a d b => Fin.ext ((uniq j l c a d b).antisymm (uniq l j d b c a))⟩
  rw [ancestor_iff H]
  constructor
  · rintro ⟨hv, j, hj, hl⟩
    let f := (s.path i ∩ s.marks).filter (v < ·)
    have hf : f.Nonempty := ⟨j,mem_filter.mpr ⟨hj,hl⟩⟩
    let a := f.min' hf
    obtain ⟨ha,hv'⟩ := mem_filter.mp (min'_mem f hf)
    let l : Fin n := ⟨a,s.pathBound _ _ (mem_inter.mp ha).1⟩
    refine ⟨l,⟨(mem_inter.mp ha).2,hv', (parent_on_path H (j:=l) (mem_inter.mp ha).1 v).2 ?_⟩,
      (mem_inter.mp ha).1⟩
    refine ⟨hv.imp_right (fun h => ⟨h,hv'⟩),?_⟩
    intro k hk hkl
    by_contra hn
    have hvk : v < k := Nat.lt_of_not_ge hn
    exact (not_lt_of_ge (min'_le f k (mem_filter.mpr ⟨hk,hvk⟩))) hkl
  · rintro ⟨j,hc,hj⟩
    exact ⟨((parent_on_path H hj v).1 hc.2.2).1.imp_right And.left,
      j.val,mem_inter.mpr ⟨hj,hc.1⟩,hc.2.1⟩

/-- Direct child clone founders in the labelled contracted tree. -/
def childRows {n} (s : History n) (v : ℕ) := univ.filter (childOf s v)

private theorem sum_child {n} {β : Type*} [AddCommMonoid β] (s : History n) (v : ℕ)
    (f : Fin n → β) : (∑ j ∈ childRows s v, f j) = ∑ j, if childOf s v j then f j else 0 :=
  Finset.sum_filter _ _

theorem childRows_card {n} (s : History n) (v : ℕ) :
    (childRows s v).card = cloneDegree s v := by
  simp only [cloneDegree,Finset.sum_boole,Nat.cast_id]
  congr 1
  ext j
  simp [childRows,childOf]

/-- Strict descendant cells partition into the genuine direct child clone
subtrees, including all the cells descending from each founding birth. -/
theorem children_mass_sum {n} {s : History n} (H : PrefixHistory s) (v : ℕ) :
    (∑ j ∈ childRows s v, descendantCount s j) = belowClone s v := by
  unfold descendantCount belowClone
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  obtain ⟨he,hu⟩ := unique_child_on_path H i v
  by_cases h : v ∈ strictCloneAncestors s i
  · obtain ⟨j,hj,hp⟩ := he.mp h
    simp only [if_pos h]
    rw [sum_eq_single j]
    · simp [hp]
    · intro k hk hne
      exact if_neg (fun hk' => hne (hu k j (mem_filter.mp hk).2 hk' hj hp))
    · intro hn
      exact (hn (mem_filter.mpr ⟨mem_univ j,hj⟩)).elim
  · rw [if_neg h]
    exact sum_eq_zero (fun j hj => if_neg (fun hp => h (he.mpr ⟨j,(mem_filter.mp hj).2,hp⟩)))

private theorem descendant_pos {n} {s : History n} (H : PrefixHistory s) (j : Fin n) :
    1 ≤ descendantCount s j := by
  have h := single_le_sum (s:=univ) (f:=fun i : Fin n => if j.val ∈ s.path i then 1 else 0)
    (fun i _ => Nat.zero_le _) (mem_univ j)
  simpa only [if_pos (H.1.selfAncestor j)] using h

def cloneRaw {n} (s : History n) (v : ℕ) :=
  CloneTree.h (belowClone s v) - ∑ j ∈ childRows s v, CloneTree.h (descendantCount s j)

def cloneGain {n} (s : History n) (v : ℕ) := cloneRaw s v / log (cloneDegree s v)
def cloneNumerator {n} (s : History n) := ∑ v ∈ range n, cloneGain s v
def historyScore {n} (s : History n) := cloneNumerator s / cloneDenominator s

private theorem star_sum {n β} [AddCommMonoid β] (s : History n) (v : ℕ) (f : Fin n → β) :
    (∑ k, f ((Fintype.equivFin {j // j ∈ childRows s v}).symm k).val) =
      ∑ j ∈ childRows s v, f j := by
  rw [Equiv.sum_comp _ (fun k : {j // j ∈ childRows s v} => f k.val)]
  exact Finset.sum_attach _ _

private theorem star_bounds {n} {s : History n} (H : PrefixHistory s) (v : ℕ) :
    0 ≤ cloneRaw s v ∧ 0 ≤ cloneGain s v ∧ cloneGain s v ≤ belowClone s v := by
  let e := Fintype.equivFin {j // j ∈ childRows s v}
  let c (k : Fin (Fintype.card {j // j ∈ childRows s v})) : CloneTree :=
    .node (descendantCount s (e.symm k).val.val) 0 Fin.elim0
  have occ (k) : occupied (c k) := by
    exact ⟨by exact_mod_cast descendant_pos H (e.symm k).val, fun i => i.elim0⟩
  have hsum : ∑ k, (c k).mass = (belowClone s v : ℝ) := by
    simp only [c,mass,univ_eq_empty,sum_empty,add_zero]
    rw [star_sum s v (fun j => (descendantCount s j : ℝ)), ← Nat.cast_sum, children_mass_sum H]
  have hpot : ∑ k, CloneTree.h (c k).mass = ∑ j ∈ childRows s v, CloneTree.h (descendantCount s j) := by
    simp only [c,mass,univ_eq_empty,sum_empty,add_zero]
    exact star_sum s v (fun j => CloneTree.h (descendantCount s j))
  have hraw : localRaw c = cloneRaw s v := by simp only [localRaw,hsum,hpot,cloneRaw]
  have hocc : occupied (.node 1 _ c) := ⟨le_rfl, occ⟩
  have hd : (CloneTree.node 1 _ c).den = belowClone s v := by
    simp only [den,hsum,c,univ_eq_empty,sum_empty,add_zero,sum_const_zero]
  have hn : (CloneTree.node 1 _ c).num = cloneGain s v := by
    change localRaw c / log _ + _ = _
    rw [hraw]
    simp [c,num,cloneGain, Fintype.card_coe,childRows_card,h]
  exact ⟨hraw ▸ localRaw_nonneg occ, hn ▸ num_nonneg_occupied hocc,
    by rw [←hn, ←hd]; exact (Research.Matching.deficit_criterion hocc).1⟩

private theorem h_nat_mono {a b : ℕ} (hle : a ≤ b) : CloneTree.h a ≤ CloneTree.h b := by
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0
    · simp [hb]
    simp only [Nat.cast_zero,h,zero_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hb))
  have hp : (0:ℝ) < a := by exact_mod_cast Nat.pos_of_ne_zero ha
  have hb : (a:ℝ) ≤ b := by exact_mod_cast hle
  exact mul_le_mul hb (log_le_log hp hb)
    (log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ha)) (Nat.cast_nonneg _)

private theorem parent_strict {n} {s : History n} (H : PrefixHistory s) (j : Fin n)
    (hj : j.val ∈ s.marks) : cloneParent s j < j.val := by
  have hj₀ : j.val ≠ 0 := by rintro hj₀; exact H.1.rootUnmarked (hj₀ ▸ hj)
  let t := (s.path j).erase j.val ∩ s.marks
  change t.sup id < j.val
  by_cases ht : t.Nonempty
  · have eq : t.sup id = t.max' ht := (Finset.sup_le fun a ha => le_max' t a ha).antisymm
      (le_sup (f:=id) (max'_mem t ht))
    rw [eq]
    obtain ⟨hne,hm⟩ := mem_erase.mp (mem_inter.mp (max'_mem t ht)).1
    exact lt_of_le_of_ne (H.1.ancestorLe _ _ hm) hne
  · rw [not_nonempty_iff_eq_empty.mp ht]; simpa using Nat.pos_of_ne_zero hj₀

private theorem sum_child_potential {n} {s : History n} (H : PrefixHistory s) (f : Fin n → ℝ) :
    (∑ v ∈ range n, ∑ j ∈ childRows s v, f j) = ∑ j, if j.val ∈ s.marks then f j else 0 := by
  simp only [sum_child]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  by_cases hj : j.val ∈ s.marks
  · have hp := parent_strict H j hj
    have h (i : ℕ) : childOf s i j ↔ i = cloneParent s j := by
      constructor
      · exact fun h => h.2.2.symm
      · rintro rfl; exact ⟨hj,hp,rfl⟩
    simp [h, hj, hp.trans j.isLt]
  · simp [childOf,hj]

private theorem no_below {n} {s : History n} (H : PrefixHistory s) (v : ℕ)
    (hv : v ≠ 0) (hm : v ∉ s.marks) : belowClone s v = 0 := by
  have h (i : Fin n) : v ∉ strictCloneAncestors s i := by
    intro h
    rcases ((ancestor_iff H i v).1 h).1 with rfl|he
    · exact hv rfl
    · exact hm (mem_inter.mp he).2
  simp [belowClone,h]

/-- The raw entropy numerator telescopes on the same labelled history. -/
theorem history_raw_bound {n} {s : History n} (H : PrefixHistory s) :
    (∑ v ∈ range n, cloneRaw s v) ≤ (n:ℝ)*log n := by
  have hb (v : ℕ) (hv : v ∈ range n) : CloneTree.h (belowClone s v) ≤
      (if v = 0 then (n:ℝ)*log n else 0) +
      (if v ∈ s.marks then CloneTree.h (descendantCount s v) else 0) := by
    by_cases h0 : v=0
    · subst v
      simp only [if_true,if_neg H.1.rootUnmarked,add_zero]
      apply h_nat_mono
      apply (belowClone_le_descendant H.1 _).trans
      unfold descendantCount
      calc
        _ ≤ ∑ _i : Fin n, 1 := sum_le_sum (fun i _ => by split_ifs <;> omega)
        _ = _ := by simp
    by_cases hm : v∈s.marks
    · simpa [h0,hm] using h_nat_mono (belowClone_le_descendant H.1 v)
    · simp [h0,hm,no_below H v h0 hm,h]
  have hs := sum_le_sum hb
  simp only [sum_add_distrib] at hs
  have hz : (∑ v ∈ range n, if v=0 then (n:ℝ)*log n else 0) ≤ (n:ℝ)*log n := by
    by_cases hn : n=0 <;> simp [hn, Nat.pos_of_ne_zero]
  rw [show (∑ v ∈ range n, cloneRaw s v) =
    (∑ v ∈ range n, CloneTree.h (belowClone s v)) -
      ∑ j : Fin n, if j.val ∈ s.marks then CloneTree.h (descendantCount s j) else 0 by
        simp only [cloneRaw,sum_sub_distrib,sum_child_potential H]]
  rw [Fin.sum_univ_eq_sum_range (fun v => if v ∈ s.marks then CloneTree.h (descendantCount s v) else 0)]
  linarith

/-- Finite pathwise decomposition of the true row numerator at any cutoff. -/
theorem history_numerator_bound {n} {s : History n} (H : PrefixHistory s) {K : ℕ} (hK : 2 ≤ K) :
    cloneNumerator s ≤
      (∑ v ∈ range n, if cloneDegree s v < K then belowClone s v else 0 : ℕ) +
      (n:ℝ)*log n / log K := by
  have hl : 0 < log (K:ℝ) := log_pos (by exact_mod_cast (show 1 < K by omega))
  have h (v : ℕ) : cloneGain s v ≤
      (if cloneDegree s v < K then (belowClone s v : ℝ) else 0) + cloneRaw s v / log K := by
    obtain ⟨hr,_,hg⟩ := star_bounds H v
    by_cases hdeg : cloneDegree s v < K
    · exact (if_pos hdeg).symm ▸ hg.trans (le_add_of_nonneg_right (div_nonneg hr hl.le))
    · simp only [if_neg hdeg,zero_add]
      apply div_le_div_of_nonneg_left hr hl
      apply log_le_log (by positivity)
      exact_mod_cast Nat.le_of_not_lt hdeg
  unfold cloneNumerator
  refine (sum_le_sum (fun v (_ : v ∈ range n) => h v)).trans ?_
  simp only [sum_add_distrib, ←sum_div, Nat.cast_sum,Nat.cast_ite,Nat.cast_zero]
  exact add_le_add_left (div_le_div_of_nonneg_right (history_raw_bound H) hl.le) _

private theorem history_score_bounds {n} {s : History n} (H : PrefixHistory s) :
    0 ≤ historyScore s ∧ historyScore s ≤ 1 := by
  have hn : 0 ≤ cloneNumerator s := sum_nonneg (fun v _ => (star_bounds H v).2.1)
  have hd : cloneNumerator s ≤ cloneDenominator s := by
    unfold cloneNumerator cloneDenominator
    rw [Nat.cast_sum]
    exact sum_le_sum (fun v _ => (star_bounds H v).2.2)
  unfold historyScore
  exact ⟨div_nonneg hn (Nat.cast_nonneg _),div_le_one_of_le₀ hd (Nat.cast_nonneg _)⟩

private theorem ratio_bound {a d low U p L : ℝ} (hp : 0 < p) (hU : 0 < U) (hL : 0 < L)
    (hlo : 0 ≤ low) (ha : a ≤ low+U/L) (hs : a/d ≤ 1) :
    a/d ≤ (4/p^2)*(d/U-p)^2 + (2/(p*U))*low + 2/(p*L) := by
  by_cases hgood : p/2 ≤ d/U
  · have hd := (le_div_iff₀ hU).mp hgood
    have hden : 0 < d := by nlinarith [mul_pos hp hU]
    have hden' : 0 < (p/2)*U := by positivity
    have e := (div_le_div_of_nonneg_left (add_nonneg hlo (div_nonneg hU.le hL.le))
      hden' hd)
    have eq : (low+U/L)/((p/2)*U) = (2/(p*U))*low + 2/(p*L) := by field_simp; ring
    rw [eq] at e
    have h₁ := div_le_div_of_nonneg_right ha hden.le
    have h₂ : 0 ≤ (4/p^2)*(d/U-p)^2 := by positivity
    linarith
  · have h : (p/2)^2 ≤ (d/U-p)^2 := by
      nlinarith [sq_nonneg (p/2-d/U), mul_nonneg hp.le (sub_nonneg.mpr (le_of_not_ge hgood))]
    have hmul := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 4/p^2)
    have he : 4/p^2 * (p/2)^2 = 1 := by field_simp; ring
    rw [he] at hmul
    have h₁ : 0 ≤ 2/(p*U)*low := by positivity
    have h₂ : 0 ≤ 2/(p*L) := by positivity
    linarith

/-- Finite mean-score bound for the *same* labelled uniform-parent and
Bernoulli-mark history, with any integer cutoff K≥2. There are n+1 cells. -/
theorem history_mean_bound {p : ℝ} (hp : 0 < p) (h1 : p ≤ 1) {n K : ℕ}
    (hn : 0 < n) (hK : 2 ≤ K) :
    let L := log (n+1 : ℝ)
    pathMean p n historyScore ≤
      (4/p^2)*(p/L+(p/L)^2) + (8*K/p^2)/L + 2/(p*log K) := by
  let N : ℝ := n+1
  let L := log N
  let U := N*L
  let low (s : History (n+1)) : ℝ := (∑ v ∈ range (n+1),
    if cloneDegree s v < K then belowClone s v else 0 : ℕ)
  let vari (s : History (n+1)) := ((cloneDenominator s : ℝ)/U-p)^2
  have hn' : 0 < N := by dsimp [N]; positivity
  have hL : 0 < L := log_pos (by dsimp [N]; exact_mod_cast (show 1 < n+1 by omega))
  have hU : 0 < U := mul_pos hn' hL
  have hlog : 0 < log (K:ℝ) := log_pos (by exact_mod_cast (show 1 < K by omega))
  have point (s : History (n+1)) (H : PrefixHistory s) : historyScore s ≤
      4/p^2 * vari s + 2/(p*U) * low s + 2/(p*log K) := by
    apply ratio_bound hp hU hlog (Nat.cast_nonneg _) _ (history_score_bounds H).2
    simpa only [Nat.cast_succ] using history_numerator_bound H hK
  have hb := pathMean_mono_prefix hp.le h1 n _ _ point
  have lin : pathMean p n (fun s => 4/p^2*vari s + 2/(p*U)*low s + 2/(p*log K)) =
      4/p^2*pathMean p n vari + 2/(p*U)*pathMean p n low + 2/(p*log K) := by
    have h := pathMean_linear p 1 1 n (fun s => 4/p^2*vari s + 2/(p*U)*low s) (fun _ => 2/(p*log K))
    simpa only [one_mul,pathMean_linear,pathMean_const] using h
  rw [lin] at hb
  have var := cloneDenominator_concentration hp.le h1 n hn
  change pathMean p n vari ≤ p/L+(p/L)^2 at var
  have small := lowDegree_weight_bound hp h1 n K (by omega)
  change pathMean p n low ≤ 4*N*K/p at small
  have t₁ := mul_le_mul_of_nonneg_left var (by positivity : 0 ≤ 4/p^2)
  have t₂ := mul_le_mul_of_nonneg_left small (by positivity : 0 ≤ 2/(p*U))
  have eq : 2/(p*U)*(4*N*K/p) = (8*K/p^2)/L := by dsimp [U]; field_simp; ring
  rw [eq] at t₂
  exact hb.trans (add_le_add_right (add_le_add t₁ t₂) _)

private theorem mean_nonneg_prefix {p : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1) (n : ℕ)
    (f : History (n+1) → ℝ) (H : ∀ s, PrefixHistory s → 0 ≤ f s) : 0 ≤ pathMean p n f := by
  simpa only [pathMean_const] using pathMean_mono_prefix hp h1 n (fun _ => 0) f H

private theorem mean_score_nonneg {p : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1) (n : ℕ) :
    0 ≤ pathMean p n historyScore :=
  mean_nonneg_prefix hp h1 n _ (fun _ H => (history_score_bounds H).1)

/-- For each fixed positive mutation probability the unconditional mean of
the actual contracted-tree score tends to zero. -/
theorem history_score_tends_zero {p : ℝ} (hp : 0 < p) (h1 : p ≤ 1) :
    Tendsto (fun n => pathMean p n historyScore) atTop (nhds 0) := by
  apply tendsto_order.2
  refine ⟨fun a ha => .of_forall fun n => ha.trans_le (mean_score_nonneg hp.le h1 n),?_⟩
  intro ε hε
  have logGrow : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have cut : Tendsto (fun K : ℕ => 2/(p*log (K:ℝ))) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (logGrow.const_mul_atTop hp)
  obtain ⟨K,hK,hs⟩ := ((eventually_ge_atTop 2).and ((tendsto_order.1 cut).2 ε hε)).exists
  let L (n : ℕ) := log (n+1:ℝ)
  have grow : Tendsto L atTop atTop := tendsto_log_atTop.comp
    (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop)
  have van (a : ℝ) : Tendsto (fun n => a / L n) atTop (nhds 0) := tendsto_const_nhds.div_atTop grow
  have lim : Tendsto (fun n => 4/p^2 * (p/L n + (p/L n)^2) + (8*K/p^2)/L n + 2/(p*log K))
      atTop (nhds (2/(p*log K))) := by
    simpa using (((((van p).add ((van p).pow 2)).const_mul (4/p^2)).add (van (8*K/p^2))).add_const (2/(p*log K)))
  filter_upwards [(tendsto_order.1 lim).2 ε hs, eventually_gt_atTop 0] with n he hn
  exact (history_mean_bound hp h1 hn hK).trans_lt he

/-- Convergence in probability, expressed directly as the finite mass
of the event that the observed score is at least a fixed threshold. -/
theorem history_score_tail_tends_zero {p ε : ℝ} (hp : 0 < p) (h1 : p ≤ 1) (hε : 0 < ε) :
    Tendsto (fun n => pathMean p n (fun s => if ε ≤ historyScore s then 1 else 0)) atTop (nhds 0) := by
  apply squeeze_zero
  · intro n
    apply mean_nonneg_prefix hp.le h1
    intro s _
    split <;> norm_num
  · intro n
    calc
      _ ≤ pathMean p n (fun s => (1/ε)*historyScore s) := by
        apply pathMean_mono_prefix hp.le h1
        intro s H
        split_ifs with h
        · simpa only [one_div_mul_eq_div,le_div_iff₀ hε,one_mul] using h
        · exact mul_nonneg (one_div_pos.mpr hε).le (history_score_bounds H).1
      _ = _ := pathMean_scale ..
  · simpa using (history_score_tends_zero hp h1).const_mul (1/ε)

/-- Every positive real moment of the same actual score tends to zero. -/
theorem history_score_moments_tend_zero {p q : ℝ} (hp : 0 < p) (h1 : p ≤ 1) (hq : 0 < q) :
    Tendsto (fun n => pathMean p n (fun s => (historyScore s)^q)) atTop (nhds 0) := by
  have nonneg (n) := mean_nonneg_prefix hp.le h1 n _ (fun _ H => rpow_nonneg (history_score_bounds H).1 q)
  apply tendsto_order.2
  refine ⟨fun a ha => .of_forall fun n => ha.trans_le (nonneg n),?_⟩
  intro ε hε
  let δ := (ε/2)^(1/q)
  have hδ : 0 < δ := rpow_pos_of_pos (by linarith) _
  have powδ : δ^q = ε/2 := by
    rw [show δ = (ε/2)^(1/q) by rfl, ← rpow_mul (by linarith : 0 ≤ ε/2),
      one_div_mul_cancel hq.ne',rpow_one]
  have lim : Tendsto (fun n => δ^q + (1/δ)*pathMean p n historyScore) atTop (nhds (δ^q)) := by
    simpa using ((history_score_tends_zero hp h1).const_mul (1/δ)).const_add (δ^q)
  filter_upwards [(tendsto_order.1 lim).2 ε (by rw [powδ]; linarith)] with n hn
  apply lt_of_le_of_lt _ hn
  calc
    _ ≤ pathMean p n (fun s => δ^q + (1/δ)*historyScore s) := by
      apply pathMean_mono_prefix hp.le h1
      intro s H
      obtain ⟨h₀,h₁⟩ := history_score_bounds H
      by_cases hs : historyScore s ≤ δ
      · exact (rpow_le_rpow h₀ hs hq.le).trans (le_add_of_nonneg_right (mul_nonneg (one_div_pos.mpr hδ).le h₀))
      · have hpow := rpow_le_one h₀ h₁ hq.le
        have ht : 1 ≤ (1/δ)*historyScore s := by rw [one_div_mul_eq_div,le_div_iff₀ hδ,one_mul]; exact le_of_not_ge hs
        exact hpow.trans (ht.trans (le_add_of_nonneg_left (rpow_nonneg hδ.le _)))
    _ = _ := by
      simpa only [one_mul,pathMean_const] using
        pathMean_linear p 1 (1/δ) n (fun _ => δ^q) historyScore

/-- Explicit version of the paper's O(1/log log N) bound. Set the degree
cutoff to the ceiling of the square root of log N. -/
theorem history_loglog_rate {p : ℝ} (hp : 0 < p) (h1 : p ≤ 1) (n : ℕ)
    (hL : 4 ≤ log (n+1:ℝ)) :
    pathMean p n historyScore ≤ (12/p+32/p^2)/log (log (n+1:ℝ)) := by
  let L := log (n+1:ℝ)
  let K := ⌈sqrt L⌉₊
  change 4 ≤ L at hL
  have hl : 0 < L := by linarith
  have ht : 0 < log L := log_pos (by linarith)
  have hs : 2 ≤ sqrt L := le_sqrt_of_sq_le (by linarith)
  have hs₀ : 0 < sqrt L := by linarith
  have hlk : sqrt L ≤ (K:ℝ) := Nat.le_ceil _
  have huk : (K:ℝ) < sqrt L+1 := Nat.ceil_lt_add_one hs₀.le
  have hK : 2 ≤ K := by exact_mod_cast hs.trans hlk
  have hn : 0 < n := by
    by_contra! he
    have e : n=0 := by omega
    simp [L,e] at hL
    linarith
  have hk : 0 < log (K:ℝ) := log_pos (by linarith)
  have hlog₂ : log L ≤ 2*log (K:ℝ) := by
    have h := log_le_log hs₀ hlk
    rw [Real.log_sqrt hl.le] at h
    linarith
  have hlogS : log L ≤ 2*sqrt L := by
    have h := log_le_sub_one_of_pos hs₀
    rw [Real.log_sqrt hl.le] at h
    linarith
  have hlogL : log L ≤ L := by linarith [log_le_sub_one_of_pos hl]
  have hFrac : 0 ≤ p/L := div_nonneg hp.le hl.le
  have hFrac₁ : p/L ≤ 1 := (div_le_one hl).mpr (by linarith)
  have hvar : 4/p^2*(p/L+(p/L)^2) ≤ (8/p)/log L := by
    calc
      _ ≤ 4/p^2*(2*(p/L)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith [mul_nonneg hFrac (sub_nonneg.mpr hFrac₁)]
      _ = (8/p)/L := by field_simp; ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) ht hlogL
  have hlow : (8*K/p^2)/L ≤ (32/p^2)/log L := by
    have hh : (K:ℝ)*log L ≤ 4*L := by
      have := mul_le_mul (show (K:ℝ) ≤ 2*sqrt L by linarith) hlogS ht.le (by positivity)
      nlinarith [Real.sq_sqrt hl.le]
    rw [div_le_div_iff₀ hl ht]
    field_simp
    apply div_le_div_of_nonneg_right _ (sq_nonneg p)
    linarith
  have hhigh : 2/(p*log K) ≤ (4/p)/log L := by
    rw [div_div, div_le_div_iff₀ (mul_pos hp hk) (mul_pos hp ht)]
    nlinarith [mul_le_mul_of_nonneg_left hlog₂ hp.le]
  have H := history_mean_bound hp h1 hn hK
  change pathMean p n historyScore ≤ _ /log L
  change pathMean p n historyScore ≤ 4/p^2*(p/L+(p/L)^2)+(8*K/p^2)/L+2/(p*log K) at H
  exact H.trans ((add_le_add (add_le_add hvar hlow) hhigh).trans_eq (by ring))

/-- Conditioning on a nonzero denominator has asymptotically unit mass. -/
theorem history_defined_mass {p : ℝ} (hp : 0 < p) (h1 : p ≤ 1) :
    Tendsto (fun n => pathMean p n (fun s => if 0 < cloneDenominator s then 1 else 0))
      atTop (nhds 1) := by
  let undef (n : ℕ) := pathMean p n (fun s => if cloneDenominator s = 0 then 1 else 0)
  have h0 : Tendsto undef atTop (nhds 0) := by
    have grow : Tendsto (fun n : ℕ => log (n+1:ℝ)) atTop atTop := tendsto_log_atTop.comp
      (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop)
    have f : Tendsto (fun n : ℕ => p/log (n+1:ℝ)) atTop (nhds 0) := tendsto_const_nhds.div_atTop grow
    apply squeeze_zero' (g:=fun n : ℕ => (1/p^2)*(p/log (n+1:ℝ)+(p/log (n+1:ℝ))^2))
    · exact .of_forall fun n => mean_nonneg_prefix hp.le h1 n _ (fun _ _ => by split <;> norm_num)
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hv := cloneDenominator_concentration hp.le h1 n hn
      let v (s : History (n+1)) := ((cloneDenominator s:ℝ)/((n+1:ℝ)*log (n+1:ℝ))-p)^2
      have e : undef n ≤ pathMean p n (fun s => (1/p^2)*v s) := by
        apply pathMean_mono_prefix hp.le h1
        intro s _
        by_cases h : cloneDenominator s = 0
        · simp [h,v,hp.ne']
        · simp only [if_neg h]
          exact mul_nonneg (by positivity) (sq_nonneg _)
      rw [pathMean_scale] at e
      exact e.trans (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 1/p^2))
    · have t : Tendsto (fun n : ℕ => (1/p^2)*(p/log (n+1:ℝ)+(p/log (n+1:ℝ))^2))
          atTop (nhds ((1/p^2)*(0+0^2))) := (f.add (f.pow 2)).const_mul (1/p^2)
      rwa [zero_pow (by decide : 2 ≠ 0), add_zero, mul_zero] at t
  have eq (n) : pathMean p n (fun s => if 0 < cloneDenominator s then 1 else 0) = 1-undef n := by
    calc
      _ = pathMean p n (fun s => 1*1 + (-1)*(if cloneDenominator s = 0 then 1 else 0)) := by
        congr 1
        funext s
        by_cases hd : cloneDenominator s=0 <;> simp [hd,Nat.pos_of_ne_zero]
      _ = _ := by
        rw [pathMean_linear p 1 (-1) n (fun _ => 1) (fun s => if cloneDenominator s = 0 then 1 else 0),
          pathMean_const]
        simp [undef,sub_eq_add_neg]
  simpa only [eq, sub_zero] using (tendsto_const_nhds.sub h0 : Tendsto (fun n => 1-undef n) atTop (nhds (1-0)))

/-- The score is coded zero when the denominator is zero. For q>0 the
numerator of the conditional moment equals the unconditional moment. -/
theorem history_conditional_moments {p q : ℝ} (hp : 0 < p) (h1 : p ≤ 1) (hq : 0 < q) :
    Tendsto (fun n =>
      pathMean p n (fun s => if 0 < cloneDenominator s then (historyScore s)^q else 0) /
      pathMean p n (fun s => if 0 < cloneDenominator s then 1 else 0)) atTop (nhds 0) := by
  have eq {n} (s : History n) : (if 0 < cloneDenominator s then (historyScore s)^q else 0) =
      (historyScore s)^q := by
    by_cases hd : cloneDenominator s=0
    · simp [hd,historyScore,Real.zero_rpow hq.ne']
    · simp [Nat.pos_of_ne_zero hd]
  simp_rw [eq]
  simpa using (history_score_moments_tend_zero hp h1 hq).div (history_defined_mass hp h1) one_ne_zero


/-- Variance about the true mean, expressed by its two raw finite moments. -/
theorem history_variance_tends_zero {p : ℝ} (hp : 0 < p) (h1 : p ≤ 1) :
    Tendsto (fun n => pathMean p n (fun s => (historyScore s)^2) - (pathMean p n historyScore)^2)
      atTop (nhds 0) := by
  have h₂ := history_score_moments_tend_zero hp h1 (q:=2) (by norm_num)
  simpa using h₂.sub ((history_score_tends_zero hp h1).pow 2)

end
end Research.Evolution
