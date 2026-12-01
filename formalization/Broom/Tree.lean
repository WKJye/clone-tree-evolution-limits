import Broom.Model
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

namespace Broom

open scoped BigOperators

noncomputable section

@[simp] lemma h_one : h 1 = 0 := by simp [h]

namespace Tree

@[simp] theorem leaves_leaf : leaf.leaves = 1 := rfl
@[simp] theorem A_leaf : leaf.A = 0 := rfl
@[simp] theorem B_leaf : leaf.B = 0 := rfl
@[simp] theorem leaves_node (k : ℕ) (c : Fin (k + 2) → Tree) :
    (node k c).leaves = ∑ i, (c i).leaves := rfl
@[simp] theorem A_node (k : ℕ) (c : Fin (k + 2) → Tree) :
    (node k c).A = rootCost (fun i => (c i).leaves) + ∑ i, (c i).A := rfl
@[simp] theorem B_node (k : ℕ) (c : Fin (k + 2) → Tree) :
    (node k c).B = ((∑ i, (c i).leaves : ℕ) : ℝ) + ∑ i, (c i).B := rfl

theorem arity_le_sum {d : ℕ} {s : Fin d → ℕ} (hs : ∀ i, 1 ≤ s i) :
    d ≤ ∑ i, s i := by
  simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hs i))

theorem one_le_leaves (t : Tree) : 1 ≤ t.leaves := by
  induction t with
  | leaf => simp
  | node k c ih =>
    have hd := arity_le_sum ih
    simp only [leaves_node]
    omega

theorem eq_leaf_of_leaves_one (t : Tree) (ht : t.leaves = 1) : t = leaf := by
  cases t with
  | leaf => rfl
  | node k c =>
    have hd := arity_le_sum (fun i => one_le_leaves (c i))
    simp only [leaves_node] at ht
    omega

theorem B_nonneg (t : Tree) : 0 ≤ t.B := by
  induction t with
  | leaf => simp
  | node k c ih =>
    change 0 ≤ ((∑ i, (c i).leaves : ℕ) : ℝ) + ∑ i, (c i).B
    exact add_nonneg (by positivity) (Finset.sum_nonneg (fun i _ => ih i))

theorem B_pos (t : Tree) (ht : 2 ≤ t.leaves) : 0 < t.B := by
  cases t with
  | leaf => simp at ht
  | node k c =>
    simp only [leaves_node] at ht
    change 0 < ((∑ i, (c i).leaves : ℕ) : ℝ) + ∑ i, (c i).B
    have hn : 0 < ∑ i, (c i).leaves := by omega
    exact add_pos_of_pos_of_nonneg (by exact_mod_cast hn)
      (Finset.sum_nonneg (fun i _ => B_nonneg (c i)))

theorem rootCost_nonneg {d : ℕ} (hd : 2 ≤ d) (s : Fin d → ℕ)
    (hs : ∀ i, 1 ≤ s i) : 0 ≤ rootCost s := by
  have hsumb : ∑ i, h (s i) ≤ h (∑ i, s i) := by
    calc
      ∑ i, h (s i) ≤ ∑ i, ((s i : ℝ) * Real.log (∑ j, s j : ℕ)) := by
        apply Finset.sum_le_sum
        intro i _
        have hsi : s i ≤ ∑ j, s j := Finset.single_le_sum (fun j _ => Nat.zero_le (s j)) (Finset.mem_univ i)
        have hp : 0 < (s i : ℝ) := by exact_mod_cast (show 0 < s i from hs i)
        exact mul_le_mul_of_nonneg_left (Real.log_le_log hp (by exact_mod_cast hsi)) (by positivity)
      _ = h (∑ i, s i) := by simp [h, ← Finset.sum_mul]
  have hlog : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ d by omega))
  exact div_nonneg (sub_nonneg.mpr hsumb) hlog

theorem A_nonneg (t : Tree) : 0 ≤ t.A := by
  induction t with
  | leaf => simp
  | node k c ih =>
    exact add_nonneg (rootCost_nonneg (by omega : 2 ≤ k + 2) _ (fun i => one_le_leaves (c i)))
      (Finset.sum_nonneg (fun i _ => ih i))

def star (k : ℕ) : Tree := node k (fun _ => leaf)
def fork (t : Tree) : Tree := node 0 (fun i => if i.val = 0 then leaf else t)

@[simp] theorem leaves_star (k : ℕ) : (star k).leaves = k + 2 := by simp [star]
@[simp] theorem B_star (k : ℕ) : (star k).B = (k + 2 : ℕ) := by simp [star]
@[simp] theorem A_star (k : ℕ) : (star k).A = (k + 2 : ℕ) := by
  have hp : 0 < Real.log ((k + 2 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < k + 2 by omega))
  simp only [star, A_node, leaves_leaf, A_leaf, Finset.sum_const_zero, add_zero, rootCost, h_one]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, h, sub_zero]
  norm_cast at hp ⊢
  exact mul_div_cancel_right₀ _ hp.ne'
@[simp] theorem J_star (k : ℕ) : (star k).J = 1 := by
  rw [J, A_star, B_star]
  exact div_self (by positivity)

@[simp] theorem leaves_fork (t : Tree) : (fork t).leaves = t.leaves + 1 := by
  simp [fork, Fin.sum_univ_two, Nat.add_comm]
@[simp] theorem B_fork (t : Tree) : (fork t).B = (t.leaves + 1 : ℕ) + t.B := by
  simp [fork, Fin.sum_univ_two, Nat.add_comm, add_comm]
@[simp] theorem A_fork (t : Tree) :
    (fork t).A = (h (t.leaves + 1) - h t.leaves) / Real.log 2 + t.A := by
  simp [fork, rootCost, Fin.sum_univ_two, Nat.add_comm]

theorem linear_node (r : ℝ) (k : ℕ) (c : Fin (k+2) → Tree) :
    (node k c).A - r * (node k c).B =
      rootCost (fun i => (c i).leaves) + (∑ i, ((c i).A - r * (c i).B))
        - r * (∑ i, (c i).leaves : ℕ) := by
  simp only [A_node, B_node, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- A finite superset of all trees of at most a given leaf count.
The same budget bounds the depth and root degree. -/
private def bounded : ℕ → Finset Tree
  | 0 => {leaf}
  | n+1 => by
    classical
    exact insert leaf ((Finset.range (n+1)).biUnion fun k =>
      (Fintype.piFinset (fun _ : Fin (k+2) => bounded n)).image (node k))

private theorem child_lt_node (k : ℕ) (c : Fin (k+2) → Tree) (i : Fin (k+2)) :
    (c i).leaves < (node k c).leaves := by
  classical
  have he : (Finset.univ.erase i).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨j,hj⟩ := he
  have hrest : (c j).leaves ≤ ∑ a ∈ Finset.univ.erase i, (c a).leaves :=
    Finset.single_le_sum (f := fun a => (c a).leaves) (fun a _ => Nat.zero_le (c a).leaves) hj
  have hp := (c j).one_le_leaves
  rw [leaves_node, ← Finset.univ.add_sum_erase _ (Finset.mem_univ i)]
  omega

private theorem mem_bounded (n : ℕ) (t : Tree) (ht : t.leaves ≤ n) : t ∈ bounded n := by
  classical
  induction n generalizing t with
  | zero => have hp := t.one_le_leaves; omega
  | succ n ih =>
    cases t with
    | leaf => simp [bounded]
    | node k c =>
      have ha := arity_le_sum (fun i => (c i).one_le_leaves)
      change (∑ i, (c i).leaves) ≤ n+1 at ht
      rw [bounded]
      apply Finset.mem_insert_of_mem
      apply Finset.mem_biUnion.mpr
      refine ⟨k, Finset.mem_range.mpr (by omega), ?_⟩
      apply Finset.mem_image_of_mem
      apply Fintype.mem_piFinset.mpr
      intro i
      apply ih
      have hlt := child_lt_node k c i
      simp only [leaves_node] at hlt
      omega

/-- A finite tree shape attaining the minimum of the ratio exists for each n ≥ 2. -/
theorem exists_minimizer (n : ℕ) (hn : 2 ≤ n) :
    ∃ t : Tree, t.leaves = n ∧ ∀ u : Tree, u.leaves = n → t.J ≤ u.J := by
  classical
  let shapes := (bounded n).filter (fun t => t.leaves = n)
  have member (t : Tree) (ht : t.leaves = n) : t ∈ shapes :=
    Finset.mem_filter.mpr ⟨mem_bounded n t ht.le, ht⟩
  have hs : (star (n-2)).leaves = n := by rw [leaves_star]; omega
  obtain ⟨t, ht, hbest⟩ := shapes.exists_min_image J ⟨_, member _ hs⟩
  exact ⟨t, (Finset.mem_filter.mp ht).2, fun u hu => hbest u (member u hu)⟩

end Tree

theorem attain_of_rec {r : ℝ} {v : ℕ → ℝ} (ho : v 1 = 0)
    (rec : ∀ m, 2 ≤ m → v m = min ((m : ℝ) * (1-r))
      (v (m-1) + (h m - h (m-1)) / Real.log 2 - r * m)) :
    ∀ m, 1 ≤ m → ∃ t : Tree, t.leaves = m ∧ t.A - r * t.B = v m := by
  intro m
  induction m with
  | zero => omega
  | succ m ih =>
    intro hm
    by_cases hz : m = 0
    · subst m
      exact ⟨.leaf, rfl, by simp [ho]⟩
    have hp : 1 ≤ m := by omega
    rcases ih hp with ⟨t, ht, hv⟩
    have hr := rec (m+1) (by omega)
    simp only [Nat.add_sub_cancel] at hr
    rcases le_total (((m+1 : ℕ) : ℝ) * (1-r))
      (v m + (h (m+1) - h m) / Real.log 2 - r * (m+1 : ℕ)) with hle | hle
    · have hn : (m-1)+2 = m+1 := by omega
      refine ⟨Tree.star (m-1), by simpa using hn, ?_⟩
      rw [Tree.A_star, Tree.B_star, hn, hr, min_eq_left hle]
      ring
    · refine ⟨t.fork, by simp [ht], ?_⟩
      rw [Tree.A_fork, Tree.B_fork, ht, hr, min_eq_right hle, ← hv]
      ring

theorem certificate_bounds {r : ℝ} {v : ℕ → ℝ} (cert : Certificate r v) (t : Tree) :
    v t.leaves ≤ t.A - r*t.B ∧ (v t.leaves = t.A - r*t.B → t.IsBroom) := by
  induction t with
  | leaf => exact ⟨by simp [cert.one], fun _ => True.intro⟩
  | node k c ih =>
    let s := fun i => (c i).leaves
    let lin := fun i => (c i).A - r*(c i).B
    have hd : 2 ≤ k+2 := by omega
    have hs : ∀ i, 1 ≤ s i := fun i => Tree.one_le_leaves (c i)
    have hi : ∀ i, v (s i) ≤ lin i := fun i => (ih i).1
    have hsum : ∑ i, v (s i) ≤ ∑ i, lin i := Finset.sum_le_sum (fun i _ => hi i)
    have hn := cert.node hd s hs
    rw [Tree.linear_node, Tree.leaves_node]
    change v (∑ i, s i) ≤ rootCost s + ∑ i, lin i - r * (∑ i, s i : ℕ) ∧
      (v (∑ i, s i) = rootCost s + ∑ i, lin i - r * (∑ i, s i : ℕ) → _)
    refine ⟨by linarith, ?_⟩
    intro he
    have hnode : v (∑ i,s i) = rootCost s + (∑ i,v (s i)) - r * (∑ i,s i : ℕ) := by linarith
    have heq : ∀ j, v (s j) = lin j := by
      intro j
      apply le_antisymm (hi j)
      by_contra! hh
      have hstrict := Finset.sum_lt_sum (s := Finset.univ) (fun i _ => hi i)
        ⟨j, Finset.mem_univ j, hh⟩
      linarith
    rcases cert.rigid hd s hs hnode with hall | ⟨hd2, j, hj⟩
    · exact Or.inl (fun i => (c i).eq_leaf_of_leaves_one (hall i))
    · refine Or.inr ⟨by omega, j, (ih j).2 (heq j), ?_⟩
      exact fun i hij => (c i).eq_leaf_of_leaves_one (hj i hij)

theorem abstract_broom
    (certificates : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ∃ v, Certificate r v)
    (t : Tree) (ht : 2 ≤ t.leaves)
    (hmin : ∀ u : Tree, u.leaves = t.leaves → t.J ≤ u.J) : t.IsBroom := by
  have htB := t.B_pos ht
  have hr0 : 0 ≤ t.J := div_nonneg t.A_nonneg t.B_nonneg
  have hn : (t.leaves - 2) + 2 = t.leaves := by omega
  have hr1 : t.J ≤ 1 := by
    simpa using hmin (.star (t.leaves - 2)) (by simpa using hn)
  obtain ⟨v, cert⟩ := certificates t.J hr0 hr1
  obtain ⟨u, hu, hv⟩ := cert.attain t.leaves (by omega)
  have hb := certificate_bounds cert t
  have htzero : t.A - t.J*t.B = 0 := by
    rw [Tree.J, div_mul_cancel₀ _ htB.ne']
    exact sub_self _
  have huB : 0 < u.B := u.B_pos (by omega)
  have hbest := (le_div_iff₀ huB).mp (hmin u hu)
  apply hb.2
  linarith [hb.1]

end
end Broom
