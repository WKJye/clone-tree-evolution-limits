import ExtensionEvolution

/-! A labelled recursive birth history is represented by its root paths and
marked births. The finite law below chooses the parent among all current cells,
and explicitly constructs the next set of paths. The lumping theorem identifies
its one-lineage event with the two-scalar recurrence. -/

namespace Research.Evolution
noncomputable section
open Finset

structure History (n : ℕ) where
  path : Fin n → Finset ℕ
  marks : Finset ℕ
  pathBound : ∀ i k, k ∈ path i → k < n
  markBound : ∀ k, k ∈ marks → k < n

def founder : History 1 where
  path := fun _ => {0}
  marks := ∅
  pathBound := by simp
  markBound := by simp

def addCell {n} (s : History n) (parent : Fin n) (mark : Bool) : History (n+1) where
  path := Fin.lastCases (insert n (s.path parent)) s.path
  marks := if mark then insert n s.marks else s.marks
  pathBound := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · intro k hk
      simp only [Fin.lastCases_last, mem_insert] at hk
      rcases hk with rfl | h
      · omega
      · exact Nat.lt_succ_of_lt (s.pathBound _ _ h)
    · intro k hk
      exact Nat.lt_succ_of_lt (s.pathBound j k (by simpa using hk))
  markBound := by
    intro k h
    cases mark <;> simp_all only [Bool.false_eq_true, ↓reduceIte, mem_insert]
    · exact Nat.lt_succ_of_lt (s.markBound k h)
    · rcases h with rfl | h
      · omega
      · exact Nat.lt_succ_of_lt (s.markBound _ h)

/-- A path contains every mark, including a possible mark on its own cell. -/
def eligible {n} (s : History n) (i : Fin n) := s.marks ⊆ s.path i

instance {n} (s : History n) (i : Fin n) : Decidable (eligible s i) :=
  inferInstanceAs (Decidable (s.marks ⊆ s.path i))

def count {n} (s : History n) : ℕ := ∑ i, if eligible s i then 1 else 0

theorem new_eligible {n} (s : History n) (i : Fin n) (b : Bool) :
    eligible (addCell s i b) (Fin.last n) ↔ eligible s i := by
  have fresh : n ∉ s.marks := fun h => (Nat.lt_irrefl _) (s.markBound _ h)
  have core : s.marks ⊆ insert n (s.path i) ↔ s.marks ⊆ s.path i := by
    constructor
    · intro h k hk
      have hm : k ≠ n := by rintro rfl; exact fresh hk
      exact (mem_insert.mp (h hk)).resolve_left hm
    · exact fun h => h.trans (subset_insert _ _)
  cases b <;> simpa [eligible, addCell, Finset.insert_subset_iff] using core

theorem old_eligible {n} (s : History n) (i j : Fin n) (b : Bool) :
    eligible (addCell s i b) j.castSucc ↔ b = false ∧ eligible s j := by
  have fresh : n ∉ s.path j := fun h => (Nat.lt_irrefl _) (s.pathBound _ _ h)
  cases b <;> simp [eligible, addCell, fresh, Finset.insert_subset_iff]

theorem count_add {n} (s : History n) (i : Fin n) (b : Bool) :
    count (addCell s i b) = (if b then 0 else count s) +
      (if eligible s i then 1 else 0) := by
  unfold count
  rw [Fin.sum_univ_castSucc]
  simp_rw [new_eligible, old_eligible]
  cases b <;> simp

/-- Average over all possible parents, treating ties as distinct labelled cells. -/
theorem parent_total {n} (s : History n) (a b : ℝ) :
    (∑ i, if eligible s i then a else b) =
      count s * a + ((n : ℝ) - count s) * b := by
  have hcast : (count s : ℝ) = ∑ i, if eligible s i then (1 : ℝ) else 0 := by
    simp [count, Nat.cast_sum, Nat.cast_ite]
  rw [hcast]
  have hterm : ∀ i, (if eligible s i then a else b) =
      (if eligible s i then (1:ℝ) else 0) * a +
        (b - (if eligible s i then (1:ℝ) else 0) * b) := by
    intro i; by_cases h : eligible s i <;> simp [h]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [sub_mul]
  simp only [← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

def fullBirth {n} (p : ℝ) (s : History n) (f : History (n+1) → ℝ) : ℝ :=
  ((1-p) * ∑ i, f (addCell s i false)) / n +
  (p * ∑ i, f (addCell s i true)) / n

theorem lump_birth {n} (hn : 0 < n) (p : ℝ) (s : History n) (f : ℕ → ℝ) :
    fullBirth p s (fun h => f (count h)) = birth p n (count s) f := by
  unfold fullBirth birth
  simp_rw [count_add]
  simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
  have hno : ∀ i, f (count s + (if eligible s i then 1 else 0)) =
      if eligible s i then f (count s+1) else f (count s) := by
    intro i; split <;> simp
  have hyes : ∀ i, f (if eligible s i then 1 else 0) =
      if eligible s i then f 1 else f 0 := by intro i; split <;> rfl
  simp_rw [hno, hyes, parent_total]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

def pathMean (p : ℝ) : (t : ℕ) → (History (t+1) → ℝ) → ℝ
  | 0, f => f founder
  | t+1, f => pathMean p t (fun s => fullBirth p s f)

theorem history_reduction (p : ℝ) (t : ℕ) (f : ℕ → ℝ) :
    pathMean p t (fun s => f (count s)) = mean p t f := by
  induction t generalizing f with
  | zero => simp [pathMean, founder, mean, count, eligible]
  | succ t ih =>
    simp only [pathMean, mean, lump_birth (Nat.succ_pos t)]
    exact ih (fun g => birth p (t+1) g f)

theorem marked_lineage_probability (p : ℝ) (t : ℕ) :
    pathMean p t (fun s => onLine (count s)) = (zeroRec p t).1 := by
  rw [history_reduction, (line_law p t).1]

end
end Research.Evolution
