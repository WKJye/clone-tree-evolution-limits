import ExtensionExtrema

/-! E06, fixed-mutation, pure-birth theorem, deterministic estimate (2).
Every extant clone has at least one cell. Self-mass at internal nodes is
retained, and a one-child vertex contributes zero local entropy. -/

namespace ExtensionExtrema.CloneTree
open Finset Real
noncomputable section

def occupied : CloneTree → Prop
  | .node w _ c => 1 ≤ w ∧ ∀ i, occupied (c i)

theorem mass_ge_one {t : CloneTree} (ht : occupied t) : 1 ≤ t.mass := by
  induction t with
  | node w n c ih =>
    have hchild (i) : 0 ≤ (c i).mass := le_trans zero_le_one (ih i (ht.2 i))
    exact ht.1.trans (le_add_of_nonneg_right (sum_nonneg (fun i _ => hchild i)))

def localRaw {n} (c : Fin n → CloneTree) : ℝ :=
  h (∑ i, (c i).mass) - ∑ i, h (c i).mass

theorem localRaw_nonneg {n} {c : Fin n → CloneTree} (hc : ∀ i, occupied (c i)) :
    0 ≤ localRaw c := by
  let M := ∑ i, (c i).mass
  have maxMass (i : Fin n) : (c i).mass ≤ M :=
    single_le_sum (fun j _ => zero_le_one.trans (mass_ge_one (hc j))) (mem_univ i)
  have bound (i : Fin n) : (c i).mass * log (c i).mass ≤ (c i).mass * log M := by
    have hi := mass_ge_one (hc i)
    exact mul_le_mul_of_nonneg_left (log_le_log (lt_of_lt_of_le zero_lt_one hi) (maxMass i))
      (zero_le_one.trans hi)
  simpa [localRaw, h, M, ← sum_mul] using sub_nonneg.mpr (sum_le_sum (fun i _ => bound i))

def treeRaw : CloneTree → ℝ
  | .node _ _ c => localRaw c + ∑ i, treeRaw (c i)

theorem raw_le_massLog {t : CloneTree} (ht : occupied t) : treeRaw t ≤ h t.mass := by
  induction t with
  | node w n c ih =>
    have ht' : 1 ≤ w ∧ ∀ i, occupied (c i) := ht
    have hb := sum_le_sum (fun i (_ : i ∈ univ) => ih i (ht'.2 i))
    simp only [treeRaw, localRaw, mass]
    refine le_trans (by linarith only [hb] :
      h (∑ i, (c i).mass) - ∑ i, h (c i).mass + ∑ i, treeRaw (c i) ≤ h (∑ i, (c i).mass)) ?_
    by_cases hn : n = 0
    · subst n
      simp only [Finset.univ_eq_empty, sum_empty, add_zero, h, zero_mul]
      exact mul_nonneg (zero_le_one.trans ht'.1) (log_nonneg ht'.1)
    · have i : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
      have hD : 1 ≤ ∑ j, (c j).mass :=
        (mass_ge_one (ht'.2 i)).trans (single_le_sum
          (fun j _ => zero_le_one.trans (mass_ge_one (ht'.2 j))) (mem_univ i))
      have hw : 0 ≤ w := zero_le_one.trans ht'.1
      unfold h
      exact mul_le_mul (le_add_of_nonneg_left hw)
        (log_le_log (lt_of_lt_of_le zero_lt_one hD) (le_add_of_nonneg_left hw))
        (log_nonneg hD) (by linarith)

/-- Contribution of nodes with at least K children to the balance numerator. -/
def above (K : ℕ) : CloneTree → ℝ
  | .node _ n c => (if K ≤ n then localRaw c / log n else 0) + ∑ i, above K (c i)

theorem above_le_raw {K : ℕ} (hK : 2 ≤ K) {t : CloneTree} (ht : occupied t) :
    above K t ≤ treeRaw t / log K := by
  have hpos : 0 < log K := log_pos (by exact_mod_cast (show 1 < K by omega))
  induction t with
  | node w n c ih =>
    have hc : ∀ i, occupied (c i) := ht.2
    simp only [above, treeRaw, add_div, Finset.sum_div]
    apply add_le_add _ (sum_le_sum (fun i _ => ih i (hc i)))
    split_ifs with ha
    · apply div_le_div_of_nonneg_left (localRaw_nonneg hc) hpos
      apply log_le_log (by positivity)
      exact_mod_cast ha
    · exact div_nonneg (localRaw_nonneg hc) hpos.le

theorem high_degree_entropy_bound {K : ℕ} (hK : 2 ≤ K) {t : CloneTree} (ht : occupied t) :
    above K t ≤ t.mass * log t.mass / log K := by
  apply (above_le_raw hK ht).trans
  apply div_le_div_of_nonneg_right (raw_le_massLog ht)
  apply log_nonneg
  exact_mod_cast (show 1 ≤ K by omega)

/-- A chain can contain a single cell or any number of unary ancestors. -/
def singleLine : CloneTree → Prop
  | .node _ n c => n ≤ 1 ∧ ∀ i, singleLine (c i)

theorem raw_strict_branch {n} {c : Fin n → CloneTree} (hn : 2 ≤ n)
    (hc : ∀ i, occupied (c i)) : 0 < localRaw c := by
  let M := ∑ i, (c i).mass
  have hgt (i : Fin n) : (c i).mass < M := by
    haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
    obtain ⟨j,hj⟩ := exists_ne i
    exact Finset.single_lt_sum hj (mem_univ i) (mem_univ j)
      (lt_of_lt_of_le zero_lt_one (mass_ge_one (hc j)))
      (fun k _ _ => zero_le_one.trans (mass_ge_one (hc k)))
  have hstrict (i : Fin n) : (c i).mass * log (c i).mass < (c i).mass * log M := by
    have hp := lt_of_lt_of_le zero_lt_one (mass_ge_one (hc i))
    exact mul_lt_mul_of_pos_left (log_lt_log hp (hgt i)) hp
  let i : Fin n := ⟨0, by omega⟩
  have hsum := Finset.sum_lt_sum (fun j (_ : j ∈ univ) => (hstrict j).le)
    ⟨i, mem_univ i, hstrict i⟩
  simpa [localRaw, h, M, ← sum_mul] using sub_pos.mpr hsum

theorem num_nonneg_occupied {t : CloneTree} (ht : occupied t) : 0 ≤ t.num := by
  induction t with
  | node w n c ih =>
    change 0 ≤ localRaw c / log n + ∑ i, (c i).num
    apply add_nonneg _ (sum_nonneg (fun i _ => ih i (ht.2 i)))
    cases n with
    | zero => simp
    | succ n => exact div_nonneg (localRaw_nonneg ht.2) (log_nonneg (by exact_mod_cast Nat.le_add_left 1 n))

theorem zero_numerator_iff_line {t : CloneTree} (ht : occupied t) : t.num = 0 ↔ t.singleLine := by
  induction t with
  | node w n c ih =>
    change localRaw c / log n + ∑ i, (c i).num = 0 ↔ n ≤ 1 ∧ ∀ i, (c i).singleLine
    have hsum := sum_nonneg (fun i (_ : i ∈ univ) => num_nonneg_occupied (ht.2 i))
    by_cases hn : n ≤ 1
    · have hzero : localRaw c / log n = 0 := by
        interval_cases n <;> simp
      rw [hzero, zero_add, and_iff_right hn, sum_eq_zero_iff_of_nonneg
        (fun i _ => num_nonneg_occupied (ht.2 i))]
      simp only [mem_univ, forall_const]
      exact forall_congr' (fun i => ih i (ht.2 i))
    · have hpos := div_pos (raw_strict_branch (by omega : 2 ≤ n) ht.2)
          (log_pos (by exact_mod_cast (show 1 < n by omega) : (1:ℝ) < (n:ℝ)))
      simp [hn, (add_pos_of_pos_of_nonneg hpos hsum).ne']

theorem den_nonnegative {t : CloneTree} (ht : occupied t) : 0 ≤ t.den := by
  induction t with
  | node w n c ih =>
    exact add_nonneg (sum_nonneg (fun i _ => zero_le_one.trans (mass_ge_one (ht.2 i))))
      (sum_nonneg (fun i _ => ih i (ht.2 i)))

theorem zero_score_iff_line {t : CloneTree} (ht : occupied t) : t.score = 0 ↔ t.singleLine := by
  cases t with
  | node w n c =>
    by_cases hn : n = 0
    · subst n
      simp [score, singleLine, den]
    · have i : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
      have hd : 0 < (node w n c).den := add_pos_of_pos_of_nonneg
        (sum_pos' (fun j _ => zero_le_one.trans (mass_ge_one (ht.2 j)))
          ⟨i, mem_univ i, lt_of_lt_of_le zero_lt_one (mass_ge_one (ht.2 i))⟩)
        (sum_nonneg (fun j _ => den_nonnegative (ht.2 j)))
      simp [score, div_eq_zero_iff, hd.ne', zero_numerator_iff_line ht]

end
end ExtensionExtrema.CloneTree
