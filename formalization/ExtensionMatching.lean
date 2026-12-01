import ExtensionCloneEntropy
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Jensen

/-! E02. Integer-weight full-score trees and the numerical matching gadgets. -/

namespace Research.Matching
open ExtensionExtrema CloneTree Real Finset
noncomputable section

/-- At every internal vertex, at least two equal-mass child subtrees. -/
def Perfect : CloneTree → Prop
  | .node _ n c => n ≠ 1 ∧ (∀ i j, (c i).mass = (c j).mass) ∧ ∀ i, Perfect (c i)

private theorem entropy_max {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) (hx : ∀ i, 0 < x i) :
    let S := ∑ i, x i
    let gain := (h S - ∑ i, h (x i)) / log n
    gain ≤ S ∧ (gain = S ↔ ∀ i j, x i = x j) := by
  dsimp only
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have hl : 0 < log n := log_pos (by exact_mod_cast (show 1<n by omega))
  let a := (∑ i, x i) / n
  have ha : 0 < a := by
    haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    exact div_pos (sum_pos (fun i _ => hx i) univ_nonempty) hp
  have hs : ∑ i, x i = n*a := by dsimp [a]; field_simp
  have hw : ∑ _ : Fin n, 1/(n:ℝ) = 1 := by simp [hp.ne', one_div]
  have hm : ∑ i, (1/(n:ℝ)) • x i = a := by simp [smul_eq_mul, ← mul_sum, a, div_eq_inv_mul]
  have hh : n*h a = h (∑ i, x i) - (∑ i, x i) * log n := by
    rw [hs]; unfold h; rw [log_mul hp.ne' ha.ne']; ring
  have hf := strictConvexOn_mul_log
  have hj := hf.convexOn.map_sum_le
    (fun (i : Fin n) (_ : i ∈ univ) => (one_div_pos.mpr hp).le) hw
    (fun i _ => (hx i).le)
  have he := hf.map_sum_eq_iff
    (fun (i : Fin n) (_ : i ∈ univ) => one_div_pos.mpr hp) hw (fun i _ => (hx i).le)
  simp only [hm, smul_eq_mul, ← mul_sum, mem_univ, forall_const] at hj he
  have hmean : 1/(n:ℝ) * ∑ i, x i = a := by simp [a, div_eq_inv_mul]
  rw [hmean] at hj he
  change h a ≤ 1/(n:ℝ) * ∑ i, h (x i) at hj
  change (h a = 1/(n:ℝ) * ∑ i, h (x i)) ↔ ∀ i, x i = a at he
  rw [one_div_mul_eq_div, le_div_iff₀ hp] at hj
  rw [one_div_mul_eq_div, eq_div_iff hp.ne'] at he
  refine ⟨(div_le_iff₀ hl).mpr (by linarith), ?_⟩
  rw [div_eq_iff hl.ne']
  constructor
  · intro hEq
    have H := he.mp (by linarith)
    exact fun i j => (H i).trans (H j).symm
  · intro H
    have A (i : Fin n) : a = x i := by
      dsimp [a]
      simp [fun j => H j i, hp.ne']
    have E := he.mpr (fun i => (A i).symm)
    linarith

/-- The full-score deficit is nonnegative; it vanishes exactly under the
integer verifier's branching condition. The leaf case has zero denominator. -/
theorem deficit_criterion {t : CloneTree} (ht : occupied t) :
    t.num ≤ t.den ∧ (t.num = t.den ↔ Perfect t) := by
  induction t with
  | node w n c ih =>
    have hc (i) := ih i (ht.2 i)
    have hl : localRaw c / log n ≤ ∑ i, (c i).mass ∧
        (localRaw c / log n = ∑ i, (c i).mass ↔
          n ≠ 1 ∧ ∀ i j, (c i).mass = (c j).mass) := by
      rcases n with _ | n
      · simp [localRaw, h]
      rcases n with _ | n
      · have hp := mass_ge_one (ht.2 (0 : Fin 1))
        simp [localRaw, show (0:ℝ) < (c 0).mass by linarith,
          show (0:ℝ) ≠ (c 0).mass by linarith, show (0:ℝ) ≤ (c 0).mass by linarith]
      · simpa [localRaw, show n+1+1 ≠ 1 by omega] using
          entropy_max (n:=n+1+1) (by omega) (fun i => (c i).mass)
            (fun i => lt_of_lt_of_le zero_lt_one (mass_ge_one (ht.2 i)))
    have H := sum_le_sum (fun i (_ : i ∈ univ) => (hc i).1)
    change _ ≤ _ ∧ (localRaw c / log n + ∑ i, (c i).num =
      (∑ i, (c i).mass) + ∑ i, (c i).den ↔ _)
    refine ⟨add_le_add hl.1 H, ?_⟩
    constructor
    · intro he
      have e₁ := hl.2.mp (by linarith [hl.1])
      have e₂ : (∑ i, (c i).num) = ∑ i, (c i).den := by linarith [hl.1]
      have heach := (sum_eq_sum_iff_of_le (fun i (_ : i ∈ univ) => (hc i).1)).mp e₂
      exact ⟨e₁.1, e₁.2, fun i => (hc i).2.mp (heach i (mem_univ i))⟩
    · rintro ⟨hn, hm, hch⟩
      rw [hl.2.mpr ⟨hn,hm⟩, sum_congr rfl (fun i _ => (hc i).2.mpr (hch i))]

/-- For a positive-integer tree with a non-leaf root, equal child masses
and absence of unary vertices characterize the actual Shannon score 1. -/
theorem full_score_iff {w : ℝ} {n : ℕ} {c : Fin n → CloneTree} (hn : 0 < n)
    (ht : occupied (.node w n c)) : (CloneTree.node w n c).score = 1 ↔ Perfect (.node w n c) := by
  haveI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hd : 0 < (CloneTree.node w n c).den := add_pos_of_pos_of_nonneg
    (sum_pos (fun i _ => lt_of_lt_of_le zero_lt_one (mass_ge_one (ht.2 i))) univ_nonempty)
    (sum_nonneg (fun i _ => den_nonnegative (ht.2 i)))
  rw [score, div_eq_one_iff_eq hd.ne']
  exact (deficit_criterion ht).2

def weightX (b x : ℕ) := b + 4*x
def weightY (b y : ℕ) := b^2 + 2*y
def weightL (b z : ℕ) := b^3 + z
def weightP (b K x : ℕ) := b^2 + 2*b^3 + 2*(K-x)

def leaf (u : ℕ) : CloneTree := .node u 0 Fin.elim0
def fork (u : ℕ) (l r : CloneTree) : CloneTree := .node u 2 ![l,r]

def gadget (b K x y z : ℕ) : CloneTree :=
  fork (weightX b x) (leaf (weightP b K x))
    (fork (weightY b y) (leaf (weightL b z)) (leaf (weightL b z)))

private theorem fork_perfect (u : ℕ) (l r : CloneTree) :
    Perfect (fork u l r) ↔ l.mass = r.mass ∧ Perfect l ∧ Perfect r := by
  simp [Perfect, fork, Fin.forall_fin_two, eq_comm]

private theorem gadget_occupied {b : ℕ} (hb : 0 < b) (K x y z : ℕ) :
    occupied (gadget b K x y z) := by
  have h₂ : 0 < b^2 := by positivity
  have h₃ : 0 < b^3 := by positivity
  simp [gadget, fork, leaf, occupied, Fin.forall_fin_two, weightX, weightY, weightP, weightL]
  norm_cast
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem fork_mass (u : ℕ) (l r : CloneTree) :
    (fork u l r).mass = u + (l.mass + r.mass) := by simp [fork, mass, Fin.sum_univ_two]

/-- The two equal-leaf subtree and the padding leaf of the actual encoded
gadget balance precisely when the three input values form a valid triple. -/
theorem gadget_perfect_iff {b K x y z : ℕ} (hx : x ≤ K) :
    Perfect (gadget b K x y z) ↔ x+y+z = K := by
  have ht := Nat.sub_add_cancel hx
  simp [gadget, fork_perfect, fork_mass, leaf, mass, Perfect, weightX, weightP, weightY, weightL]
  exact_mod_cast (show b^2 + 2*b^3 + 2*(K-x) = b^2 + 2*y + ((b^3+z)+(b^3+z)) ↔ _ by omega)

private theorem gadget_mass {b K x y z : ℕ} (H : x+y+z = K) :
    (gadget b K x y z).mass = (b+2*b^2+4*b^3+4*K : ℕ) := by
  have hs : K-x = y+z := by omega
  simp only [gadget, fork_mass, leaf, mass, univ_eq_empty, sum_empty, add_zero]
  simp only [weightX, weightY, weightP, weightL, hs, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [← H]
  push_cast
  ring

def base (m K : ℕ) := 1 + 4*m*K + 4*m

def rootWeight {m : ℕ} (b K : ℕ) (x y z : Fin m → ℕ) : ℕ :=
  1 + ∑ i, (weightX b (x i) + weightP b K (x i) + weightY b (y i) + 2*weightL b (z i))

/-- Two independent permutations match individual occurrences, including duplicates. -/
def Solvable {ι : Type*} (x y z : ι → ℕ) (K : ℕ) :=
  ∃ σ τ : Equiv.Perm ι, ∀ i, x i + y (σ i) + z (τ i) = K

def assignedTree {m : ℕ} (x y z : Fin m → ℕ) (K : ℕ)
    (σ τ : Equiv.Perm (Fin m)) : CloneTree :=
  let b := base m K
  .node (rootWeight b K x y z) m (fun i => gadget b K (x i) (y (σ i)) (z (τ i)))

/-- For the canonical height-three placement, full score is equivalent,
occurrence by occurrence, to the supplied pair of permutations solving N3DM. -/
theorem assigned_full_iff {m K : ℕ} (hm : 2 ≤ m)
    (x y z : Fin m → ℕ) (hx : ∀ i, x i ≤ K) (σ τ : Equiv.Perm (Fin m)) :
    (assignedTree x y z K σ τ).score = 1 ↔ ∀ i, x i + y (σ i) + z (τ i) = K := by
  let b := base m K
  have hroot : 1 ≤ rootWeight b K x y z := by unfold rootWeight; omega
  have occ : occupied (assignedTree x y z K σ τ) :=
    ⟨by exact_mod_cast hroot, fun _ => gadget_occupied (show 0 < b by dsimp [b,base]; omega) ..⟩
  rw [assignedTree, full_score_iff (by omega) occ]
  constructor
  · exact fun H i => (gadget_perfect_iff (hx i)).1 (H.2.2 i)
  · intro H
    exact ⟨by omega, fun i j => (gadget_mass (b:=b) (H i)).trans (gadget_mass (H j)).symm,
      fun i => (gadget_perfect_iff (hx i)).2 (H i)⟩

theorem canonical_reduction {m K : ℕ} (hm : 2 ≤ m) (x y z : Fin m → ℕ) (hx : ∀ i, x i ≤ K) :
    (∃ σ τ : Equiv.Perm (Fin m), (assignedTree x y z K σ τ).score = 1) ↔ Solvable x y z K :=
  exists_congr fun σ => exists_congr fun τ => assigned_full_iff hm x y z hx σ τ

/-- The multiset supplied to the tree problem, preserving duplicate weights. -/
def inventory : CloneTree → Multiset ℝ
  | .node w _ c => {w} + ∑ i, inventory (c i)

theorem assigned_inventory {m : ℕ} (x y z : Fin m → ℕ) (K : ℕ)
    (σ τ : Equiv.Perm (Fin m)) :
    inventory (assignedTree x y z K σ τ) = inventory (assignedTree x y z K 1 1) := by
  simp only [assignedTree, gadget, fork, leaf, inventory, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, univ_eq_empty, sum_empty, add_zero, sum_add_distrib, Equiv.Perm.one_apply]
  rw [Equiv.sum_comp σ (fun i => ({(weightY (base m K) (y i) : ℝ)} : Multiset ℝ)),
    Equiv.sum_comp τ (fun i => ({(weightL (base m K) (z i) : ℝ)} : Multiset ℝ))]

/-- Original occurrences and extra dummy occurrences have disjoint indices. -/
def padded {m d : ℕ} (a : Fin m → ℕ) (dummy : ℕ) : Fin m ⊕ Fin d → ℕ :=
  Sum.elim (fun i => 10*a i) (fun _ => dummy)

private theorem perm_on_originals {m d : ℕ} (σ : Equiv.Perm (Fin m ⊕ Fin d))
    (H : ∀ i, ∃ j, σ (.inl i) = .inl j) :
    ∃ σ₀ : Equiv.Perm (Fin m), ∀ i, σ (.inl i) = .inl (σ₀ i) := by
  choose f hf using H
  have hi : Function.Injective f := by
    intro i j he
    apply Sum.inl.inj
    apply σ.injective
    rw [hf, hf, he]
  exact ⟨Equiv.ofBijective f ⟨hi, Finite.surjective_of_injective hi⟩, hf⟩

/-- Padding by any number of (1,2,10K−3) triples, including zero, preserves
solvability in both directions. Permutations act on individual occurrences. -/
theorem padding_iff {m d K : ℕ} (hK : 0 < K) (x y z : Fin m → ℕ) :
    Solvable (padded (d:=d) x 1) (padded y 2) (padded z (10*K-3)) (10*K) ↔
      Solvable x y z K := by
  constructor
  · rintro ⟨σ, τ, H⟩
    have orig (i : Fin m) : (∃ j, σ (.inl i) = .inl j) ∧ (∃ j, τ (.inl i) = .inl j) := by
      have h := H (.inl i)
      cases he : σ (.inl i) with
      | inl j =>
        refine ⟨⟨j,rfl⟩, ?_⟩
        cases ht : τ (.inl i) with
        | inl l => exact ⟨l,rfl⟩
        | inr l => simp [he, ht, padded] at h; omega
      | inr j =>
        cases ht : τ (.inl i) <;> simp [he, ht, padded] at h <;> omega
    obtain ⟨σ₀,hσ⟩ := perm_on_originals σ (fun i => (orig i).1)
    obtain ⟨τ₀,hτ⟩ := perm_on_originals τ (fun i => (orig i).2)
    refine ⟨σ₀,τ₀,fun i => ?_⟩
    have h := H (.inl i)
    simp [hσ, hτ, padded] at h
    omega
  · rintro ⟨σ,τ,H⟩
    refine ⟨σ.sumCongr (Equiv.refl (Fin d)), τ.sumCongr (Equiv.refl (Fin d)), ?_⟩
    rintro (i | i) <;> simp [padded, Equiv.sumCongr_apply]
    · have hi := H i
      omega
    · omega

def multiplicity {m : ℕ} (a : Fin m → ℕ) (v : ℕ) := Fintype.card {i // a i = v}

private theorem match_fibers {m : ℕ} (a f : Fin m → ℕ)
    (hc : ∀ v, multiplicity a v = multiplicity f v) :
    ∃ e : Equiv.Perm (Fin m), ∀ i, f (e i) = a i := by
  let e (v : ℕ) : {i // a i = v} ≃ {j // f j = v} := Fintype.equivOfCardEq (hc v)
  exact ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩

private theorem perm_count {m : ℕ} (a : Fin m → ℕ) (σ : Equiv.Perm (Fin m)) (v : ℕ) :
    multiplicity (fun i => a (σ i)) v = multiplicity a v :=
  Fintype.card_congr (Equiv.subtypeEquivOfSubtype (p:=fun i => a i = v) σ)

/-- Index by Y occurrences. For each x value two slots are available for each X,
one P is used for each original X, and the rest are occupied by Y. Each Y
uses two equal L values. These valuewise equations suffice even if one X
has two P children and another X of the same value has two Y children. -/
theorem slot_recovery_iff {m K : ℕ} (x y z : Fin m → ℕ) :
    (∃ a c : Fin m → ℕ, (∀ i, a i + y i + c i = K) ∧
      (∀ v, multiplicity a v + multiplicity x v = 2 * multiplicity x v) ∧
      (∀ v, 2 * multiplicity c v = 2 * multiplicity z v)) ↔ Solvable x y z K := by
  constructor
  · rintro ⟨a,c,H,hx,hz⟩
    obtain ⟨e,he⟩ := match_fibers x a (fun v => by have := hx v; omega)
    obtain ⟨f,hf⟩ := match_fibers c z (fun v => by have := hz v; omega)
    exact ⟨e, e.trans f, fun i => by simpa [hf, he] using H (e i)⟩
  · rintro ⟨σ,τ,H⟩
    refine ⟨fun i => x (σ.symm i), fun i => z ((σ.symm.trans τ) i), ?_, ?_, ?_⟩
    · intro i
      simpa using H (σ.symm i)
    · intro v
      rw [perm_count]
      omega
    · intro v
      rw [perm_count]

def encode (b a i j k : ℕ) := a+b*(i+b*(j+b*k))

private theorem two_digits {b a a' t t' : ℕ} (ha : a < b) (ha' : a' < b)
    (H : a+b*t = a'+b*t') : a = a' ∧ t = t' := by
  have hb : 0 < b := by omega
  have h₁ := congrArg (· % b) H
  have h₂ := congrArg (· / b) H
  simpa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt ha', Nat.add_mul_div_left _ _ hb,
    Nat.div_eq_of_lt ha, Nat.div_eq_of_lt ha'] using And.intro h₁ h₂

/-- Exact four-coordinate comparison in the no-carry range. The top digit
can be arbitrarily large; only the three lower digits need bounds. -/
theorem compare_coordinates {b a i j k a' i' j' k' : ℕ}
    (ha : a < b) (hi : i < b) (hj : j < b) (ha' : a' < b) (hi' : i' < b) (hj' : j' < b) :
    encode b a i j k = encode b a' i' j' k' ↔ a = a' ∧ i = i' ∧ j = j' ∧ k = k' := by
  constructor
  · intro H
    obtain ⟨ea,hr⟩ := two_digits ha ha' H
    obtain ⟨ei,hr⟩ := two_digits hi hi' hr
    exact ⟨ea,ei,two_digits hj hj' hr⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    rfl

/-- In an equal-coordinate split of m prime markers exactly m children get
one marker each. -/
theorem prime_split {m d u : ℕ} (hp : m.Prime) (hd : 2 ≤ d) (H : d*u = m) :
    d = m ∧ u = 1 := by
  have he := (hp.eq_one_or_self_of_dvd d ⟨u,H.symm⟩).resolve_left (by omega)
  have hm := hp.pos
  subst d
  exact ⟨rfl, by nlinarith⟩

/-- Tags are witnesses for the input inventory. All four tag kinds may occur
at any vertex of a candidate tree. -/
inductive Tag where
  | X (v : ℕ) | Y (v : ℕ) | L (v : ℕ) | P (v : ℕ)
  deriving DecidableEq

def digit (K : ℕ) (j : Fin 4) : Tag → ℕ
  | .X x => ![4*x,1,0,0] j
  | .Y y => ![2*y,0,1,0] j
  | .L z => ![z,0,0,1] j
  | .P x => ![2*(K-x),0,1,2] j

inductive TaggedTree where
  | node (tag : Tag) (arity : ℕ) (children : Fin arity → TaggedTree)

namespace TaggedTree

def total (f : Tag → ℕ) : TaggedTree → ℕ
  | .node tag _ c => f tag + ∑ i, total f (c i)

def tags : TaggedTree → Multiset Tag
  | .node tag _ c => {tag} + ∑ i, tags (c i)

def realized (K b : ℕ) : TaggedTree → CloneTree
  | .node tag n c => .node (encode b (digit K 0 tag) (digit K 1 tag)
      (digit K 2 tag) (digit K 3 tag)) n (fun i => realized K b (c i))

theorem realized_mass (K b : ℕ) (t : TaggedTree) :
    (t.realized K b).mass = (encode b (t.total (digit K 0)) (t.total (digit K 1))
        (t.total (digit K 2)) (t.total (digit K 3)) : ℕ) := by
  induction t with
  | node tag n c ih =>
    simp only [realized, mass, ih, total, encode, Nat.cast_add, Nat.cast_mul,
      Nat.cast_sum, sum_add_distrib, ← mul_sum]
    ring

def Split (K : ℕ) : TaggedTree → Prop
  | .node _ n c => n ≠ 1 ∧ (∀ i j k, (c i).total (digit K k) = (c j).total (digit K k)) ∧
      ∀ i, Split K (c i)

private theorem child_bound (f : Tag → ℕ) (t : Tag) {n : ℕ} (c : Fin n → TaggedTree)
    (i : Fin n) : (c i).total f ≤ (node t n c).total f :=
  (Finset.single_le_sum (fun j _ => Nat.zero_le ((c j).total f)) (mem_univ i)).trans
    (Nat.le_add_left _ _)

/-- The scalar full-score verifier forces coordinatewise equality throughout
an arbitrary tagged tree if the entire inventory fits the base. -/
theorem split_of_perfect {K b : ℕ} {t : TaggedTree} (hp : Perfect (t.realized K b))
    (hsmall : ∀ j : Fin 4, t.total (digit K j) < b) : t.Split K := by
  induction t with
  | node t n c ih =>
    obtain ⟨hn,eq,hc⟩ := hp
    have bound (i : Fin n) (j : Fin 4) : (c i).total (digit K j) < b :=
      (child_bound _ t c i).trans_lt (hsmall j)
    refine ⟨hn, ?_, fun i => ih i (hc i) (bound i)⟩
    intro i j k
    have he := eq i j
    simp only [realized_mass] at he
    have he' : encode b ((c i).total (digit K 0)) ((c i).total (digit K 1))
        ((c i).total (digit K 2)) ((c i).total (digit K 3)) =
      encode b ((c j).total (digit K 0)) ((c j).total (digit K 1))
        ((c j).total (digit K 2)) ((c j).total (digit K 3)) := by exact_mod_cast he
    have e := (compare_coordinates (bound i 0) (bound i 1) (bound i 2)
      (bound j 0) (bound j 1) (bound j 2)).mp he'
    fin_cases k
    · exact e.1
    · exact e.2.1
    · exact e.2.2.1
    · exact e.2.2.2

private theorem split_sum {K n : ℕ} {t : Tag} {c : Fin n → TaggedTree}
    (hs : (node t n c).Split K) (i : Fin n) (j : Fin 4) :
    (node t n c).total (digit K j) = digit K j t + n * (c i).total (digit K j) := by
  simp [total, fun l => hs.2.1 l i j]

private theorem has_marker (K : ℕ) (t : TaggedTree) :
    0 < t.total (digit K 1) + t.total (digit K 2) + t.total (digit K 3) := by
  cases t with
  | node t n c =>
    cases t <;> simp [total,digit]

private theorem unique_at_root {K n : ℕ} {tag : Tag} {c : Fin n → TaggedTree}
    (hs : (node tag n c).Split K) {j : Fin 4}
    (h : (node tag n c).total (digit K j) = 1) : digit K j tag = 1 := by
  by_cases hn : n = 0
  · subst n; simpa [total] using h
  have e := split_sum hs (⟨0,Nat.pos_of_ne_zero hn⟩ : Fin n) j
  have ht := hs.1
  by_contra H
  have ha : digit K j tag = 0 := by omega
  rw [h,ha,zero_add] at e
  have := Nat.eq_one_of_mul_eq_one_right e.symm
  omega

private theorem no_children {K n : ℕ} {tag : Tag} {c : Fin n → TaggedTree}
    (hs : (node tag n c).Split K)
    (h : ∀ j : Fin 4, j ≠ 0 → (node tag n c).total (digit K j) = digit K j tag) : n = 0 := by
  by_contra hn
  let i : Fin n := ⟨0,Nat.pos_of_ne_zero hn⟩
  have hz (j : Fin 4) (hj : j ≠ 0) : (c i).total (digit K j) = 0 := by
    have e := split_sum hs i j
    rw [h j hj] at e
    have ez : n * (c i).total (digit K j) = 0 := by omega
    exact (Nat.mul_eq_zero.mp ez).resolve_left hn
  have H := has_marker K (c i)
  rw [hz 1 (by decide), hz 2 (by decide), hz 3 (by decide)] at H
  omega

private theorem one_leaf {K : ℕ} {t : TaggedTree} (hs : t.Split K)
    (hi : t.total (digit K 1) = 0) (hj : t.total (digit K 2) = 0)
    (hk : t.total (digit K 3) = 1) :
    ∃ z, t.tags = {Tag.L z} ∧ t.total (digit K 0) = z := by
  cases t with
  | node tag n c =>
    have hm := unique_at_root hs hk
    cases tag with
    | X x => simp [digit] at hm
    | Y y => simp [digit] at hm
    | P x => simp [digit] at hm
    | L z =>
      have hn := no_children hs (fun j h => by
        fin_cases j
        · exact (h rfl).elim
        · exact hi
        · exact hj
        · exact hk)
      subst n
      exact ⟨z, by simp [tags], by simp [total,digit]⟩

/-- A slot is either the matching P leaf or a Y with a pair of equal L
leaves of value z satisfying the numerical equation. -/
def Slot (K x : ℕ) (t : TaggedTree) : Prop :=
  t.tags = {Tag.P x} ∨
    ∃ y z, t.tags = {Tag.Y y} + {Tag.L z} + {Tag.L z} ∧ x + y + z = K

private theorem degree_two {K n : ℕ} {tag : Tag} {c : Fin n → TaggedTree}
    (hs : (node tag n c).Split K) (j : Fin 4) (hTag : digit K j tag = 0)
    (H : (node tag n c).total (digit K j) = 2) : n = 2 := by
  have hn : n ≠ 0 := by
    rintro rfl
    simp [total, hTag] at H
  let i : Fin n := ⟨0,Nat.pos_of_ne_zero hn⟩
  have he := split_sum hs i j
  rw [H,hTag,zero_add] at he
  exact (prime_split Nat.prime_two (by have := hs.1; omega) he.symm).1

/-- Decoder for *arbitrary* tree shapes of the required slot mass. It
derives the arity and all lower labels from equal coordinate totals. -/
theorem classify_slot {K x : ℕ} {t : TaggedTree} (hx : x < K) (hs : t.Split K)
    (h₀ : t.total (digit K 0) = 2*(K-x)) (hi : t.total (digit K 1) = 0)
    (hj : t.total (digit K 2) = 1) (hk : t.total (digit K 3) = 2) : Slot K x t := by
  cases t with
  | node tag n c =>
    have hm := unique_at_root hs hj
    cases tag with
    | X u => simp [digit] at hm
    | L z => simp [digit] at hm
    | P u =>
      have hn := no_children hs (fun j h => by
        fin_cases j
        · exact (h rfl).elim
        · exact hi
        · exact hj
        · exact hk)
      subst n
      simp [total,digit] at h₀
      have he : u = x := by omega
      exact Or.inl (by simp [tags,he])
    | Y y =>
      have hn := degree_two hs 3 rfl hk
      subst n
      have leaves (i : Fin 2) : ∃ z, (c i).tags = {Tag.L z} ∧ (c i).total (digit K 0) = z := by
        apply one_leaf (hs.2.2 i)
        · have he := split_sum hs i 1
          rw [hi] at he; change 0 = 0+2*_ at he; omega
        · have he := split_sum hs i 2
          rw [hj] at he; change 1 = 1+2*_ at he; omega
        · have he := split_sum hs i 3
          rw [hk] at he; change 2 = 0+2*_ at he; omega
      obtain ⟨z,hz,hl⟩ := leaves 0
      obtain ⟨z',hz',hl'⟩ := leaves 1
      have eq := hs.2.1 0 1 0
      rw [hl, hl'] at eq
      rw [← eq] at hz'
      refine Or.inr ⟨y,z,?_,?_⟩
      · simp only [tags, Fin.sum_univ_two, hz, hz', add_assoc]
      · have he := split_sum hs 0 0
        rw [h₀,hl] at he
        change 2*(K-x) = 2*y+2*z at he
        omega

/-- Shape and numerical decoding of a whole branch at the root. No
restriction on the arities or topology has been placed on the input tree. -/
theorem classify_branch {K n : ℕ} {tag : Tag} {c : Fin n → TaggedTree}
    (hs : (node tag n c).Split K)
    (valid : ∀ x, tag = Tag.X x → x < K)
    (h₀ : (node tag n c).total (digit K 0) = 4*K)
    (hi : (node tag n c).total (digit K 1) = 1)
    (hj : (node tag n c).total (digit K 2) = 2)
    (hk : (node tag n c).total (digit K 3) = 4) :
    ∃ x, tag = Tag.X x ∧ n = 2 ∧ ∀ i, Slot K x (c i) := by
  have hm := unique_at_root hs hi
  cases tag with
  | Y y => simp [digit] at hm
  | L z => simp [digit] at hm
  | P u => simp [digit] at hm
  | X x =>
    have hn := degree_two hs 2 rfl hj
    subst n
    have hx := valid x rfl
    refine ⟨x,rfl,rfl,fun i => classify_slot hx (hs.2.2 i) ?_ ?_ ?_ ?_⟩
    · have he := split_sum hs i 0
      rw [h₀] at he; change 4*K = 4*x+2*_ at he; omega
    · have he := split_sum hs i 1
      rw [hi] at he; change 1 = 1+2*_ at he; omega
    · have he := split_sum hs i 2
      rw [hj] at he; change 2 = 0+2*_ at he; omega
    · have he := split_sum hs i 3
      rw [hk] at he; change 4 = 0+2*_ at he; omega

/-- Given an arbitrary forest immediately below R, equality of encoded
branch masses and the four global totals force the prime arity, the complete
vector of *every* root branch and the internal slot classification. -/
theorem decode_root_forest {m K b d : ℕ} (hp : m.Prime) (hd : 2 ≤ d)
    (c : Fin d → TaggedTree)
    (heq : ∀ i j, ((c i).realized K b).mass = ((c j).realized K b).mass)
    (hperf : ∀ i, Perfect ((c i).realized K b))
    (hbound : ∀ j : Fin 4, (∑ i, (c i).total (digit K j)) < b)
    (h₀ : ∑ i, (c i).total (digit K 0) = 4*m*K)
    (hi : ∑ i, (c i).total (digit K 1) = m)
    (hj : ∑ i, (c i).total (digit K 2) = 2*m)
    (hk : ∑ i, (c i).total (digit K 3) = 4*m)
    (valid : ∀ u i, Tag.X u ∈ (c i).tags → u < K) :
    d = m ∧ ∀ i, match c i with
      | node tag n g => ∃ x, tag = Tag.X x ∧ n = 2 ∧ ∀ l, Slot K x (g l) := by
  have small (i : Fin d) (j : Fin 4) : (c i).total (digit K j) < b :=
    (single_le_sum (fun l _ => Nat.zero_le ((c l).total (digit K j))) (mem_univ i)).trans_lt (hbound j)
  have equal (i l : Fin d) (j : Fin 4) : (c i).total (digit K j) = (c l).total (digit K j) := by
    have e := heq i l
    rw [realized_mass, realized_mass, Nat.cast_inj] at e
    have h := (compare_coordinates (small i 0) (small i 1) (small i 2)
      (small l 0) (small l 1) (small l 2)).mp e
    fin_cases j
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2
  have split (j : Fin 4) (i : Fin d) :
      (∑ l, (c l).total (digit K j)) = d*(c i).total (digit K j) := by
    simp [fun l => equal l i j]
  have de := (prime_split hp hd ((split 1 ⟨0,by omega⟩).symm.trans hi)).1
  refine ⟨de, fun i => ?_⟩
  have s := split_of_perfect (hperf i) (small i)
  have e₀ := (split 0 i).symm.trans h₀
  have ei := (split 1 i).symm.trans hi
  have ej := (split 2 i).symm.trans hj
  have ek := (split 3 i).symm.trans hk
  have v := fun u => valid u i
  cases ht : c i with
  | node tag n g =>
    rw [ht] at s e₀ ei ej ek v
    apply classify_branch s
    · intro x he
      exact v x (by simp [tags, he])
    · apply Nat.eq_of_mul_eq_mul_left (show 0 < d by omega)
      rw [e₀, de]; ring
    · apply Nat.eq_of_mul_eq_mul_left (show 0 < d by omega)
      rw [ei, de, mul_one]
    · apply Nat.eq_of_mul_eq_mul_left (show 0 < d by omega)
      rw [ej, de, mul_comm]
    · apply Nat.eq_of_mul_eq_mul_left (show 0 < d by omega)
      rw [ek, de, mul_comm]

end TaggedTree

private theorem contained_weight_le {t : CloneTree} (ht : occupied t) {v : ℝ}
    (hv : v ∈ inventory t) : v ≤ t.mass := by
  induction t with
  | node w n c ih =>
    simp only [inventory, Multiset.mem_add, Multiset.mem_singleton, Finset.mem_sum,
      mem_univ, true_and] at hv
    rcases hv with rfl | ⟨i,hi⟩
    · exact le_add_of_nonneg_right (sum_nonneg (fun j _ => zero_le_one.trans (mass_ge_one (ht.2 j))))
    · exact (ih i (ht.2 i) hi).trans
        ((single_le_sum (fun j _ => zero_le_one.trans (mass_ge_one (ht.2 j))) (mem_univ i)).trans
          (le_add_of_nonneg_left (zero_le_one.trans ht.1)))

/-- A node with more than half the total self-weight is forced to be the
root of any perfect tree with those weights. -/
theorem dominant_root {w v : ℝ} {n : ℕ} {c : Fin n → CloneTree}
    (ht : occupied (.node w n c)) (hp : Perfect (.node w n c))
    (hv : v ∈ inventory (.node w n c)) (hbig : (CloneTree.node w n c).mass < 2*v) : v = w := by
  simp only [inventory, Multiset.mem_add, Multiset.mem_singleton, Finset.mem_sum,
    mem_univ, true_and] at hv
  rcases hv with h | ⟨i,hi⟩
  · exact h
  · have hle := contained_weight_le (ht.2 i) hi
    have hsum : (∑ j, (c j).mass) = n*(c i).mass := by simp [fun j => hp.2.1 j i]
    have hdeg : 2 ≤ n := by have := i.isLt; have := hp.1; omega
    have hw := ht.1
    have hm := mass_ge_one (ht.2 i)
    have hn : (2:ℝ) ≤ n := by exact_mod_cast hdeg
    rw [mass,hsum] at hbig
    nlinarith

end
end Research.Matching
