module

public import SymPlGH.Paper.Section14PlusDiscLetterMap
public import SymPlGH.Paper.Section14PlusDiscFamilyGroupIndex

/-! Leaf intervals and letter numbers at entries of the letter map. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

/-- The number of a letter lies in the whole word, and its leaf lies in the nested cup. -/
theorem cupGroupIndex_bounds {ls : List ℕ} {o : ℕ} {x : ℕ × ℕ} {i : ℕ}
    (h : cupGroupIndex ls o x = some i) :
    o ≤ x.1 ∧ x.1 < o + (3 * ls.length - 2) ∧ i < ls.sum := by
  induction ls generalizing o i with
  | nil => simp [cupGroupIndex] at h
  | cons n ls ih =>
    cases ls with
    | nil =>
      rw [cupGroupIndex] at h
      split at h
      · simp only [Option.some.injEq] at h
        simp only [List.sum_cons, List.sum_nil, List.length_cons, List.length_nil]
        omega
      · contradiction
    | cons m ns =>
      rw [cupGroupIndex] at h
      simp only [List.length_cons, List.sum_cons]
      split at h
      · split at h
        · simp only [Option.some.injEq] at h
          omega
        · contradiction
      · split at h
        · rename_i he
          simp only [List.length_cons] at he
          split at h
          · simp only [Option.some.injEq] at h
            omega
          · contradiction
        · obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
          have h' := ih hj
          simp only [List.length_cons, List.sum_cons] at h'
          omega

end SymPlGH.Paper.Section14Record

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

private theorem identsLetter_sum_lt {ls : List ℕ} {r t : ℕ} (h : t < ls.getD r 0) :
    (ls.take r).sum + t < ls.sum := by
  induction ls generalizing r with
  | nil => simp at h
  | cons n ls ih =>
    cases r with
    | zero =>
      simp only [List.getD_cons_zero] at h
      simp only [List.take_zero, List.sum_nil, List.sum_cons]
      omega
    | succ r =>
      rw [List.getD_cons_succ] at h
      rw [List.take_succ_cons, List.sum_cons, List.sum_cons, Nat.add_assoc]
      exact Nat.add_lt_add_left (ih h) _

theorem identsLetter_bounds {ls : List ℕ} {rel t i : ℕ} (h : identsLetter ls rel t = some i) :
    rel < ls.length ∧ i < ls.sum := by
  unfold identsLetter at h
  split at h
  · rename_i ht
    cases h
    exact ⟨ht.1, identsLetter_sum_lt ht.2⟩
  · contradiction

theorem identsLetter_at_bounds {ls : List ℕ} {o : ℕ} {x : ℕ × ℕ} {i : ℕ}
    (h : identsLetter ls (x.1 - o) x.2 = some i) : x.1 < o + ls.length ∧ i < ls.sum := by
  obtain ⟨hl,hi⟩ := identsLetter_bounds h
  exact ⟨by omega, hi⟩

/-- Number of leaves covered by each ordinary kind of entry. External entries are excluded
from the interval theorem because their addresses are interpreted by a separate map. -/
def LetterPart.width : LetterPart → ℕ
  | .loc n => n
  | .cup _ _ => 1
  | .cups ls => 3 * ls.length - 2
  | .idents ls _ _ | .front ls _ _ _ | .back ls _ => ls.length
  | .ext _ _ => 0

variable {P : PlusData} {ws : WordProgram} {c : CExpr P.R.signature}
  {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {e : LetterEntry} {x y : ℕ × ℕ}

/-- Any successful ordinary entry lookup reads a letter within its leaf interval. -/
theorem letterAtEntry_bounds (hne : ∀ tag args, e.2.2.2.2 ≠ .ext tag args)
    (h : letterAtEntry ws c extMap e x = some y) :
    e.2.2.2.1 ≤ x.1 ∧ x.1 < e.2.2.2.1 + e.2.2.2.2.width := by
  obtain ⟨p, w, q, o, part⟩ := e
  cases part <;> simp only [letterAtEntry, LetterPart.width] at h ⊢
  · split at h
    · assumption
    · contradiction
  · split at h
    · omega
    · contradiction
  · obtain ⟨i, hi, -⟩ := Option.map_eq_some_iff.mp h
    have hh := cupGroupIndex_bounds hi
    exact ⟨hh.1, hh.2.1⟩
  · split at h
    · obtain ⟨i, hi, -⟩ := Option.bind_eq_some_iff.mp h
      exact ⟨by assumption, (identsLetter_at_bounds hi).1⟩
    · contradiction
  · split at h
    · obtain ⟨i, hi, -⟩ := Option.bind_eq_some_iff.mp h
      exact ⟨by assumption, (identsLetter_at_bounds hi).1⟩
    · contradiction
  · split at h
    · obtain ⟨i, hi, -⟩ := Option.bind_eq_some_iff.mp h
      exact ⟨by assumption, (identsLetter_at_bounds hi).1⟩
    · contradiction
  · exact False.elim (hne _ _ rfl)

/-- A lookup outside the leaf interval can be skipped in the search for the first entry. -/
theorem letterAtEntry_none_of_outside (hne : ∀ tag args, e.2.2.2.2 ≠ .ext tag args)
    (hout : x.1 < e.2.2.2.1 ∨ e.2.2.2.1 + e.2.2.2.2.width ≤ x.1) :
    letterAtEntry ws c extMap e x = none := by
  cases h : letterAtEntry ws c extMap e x with
  | none => rfl
  | some y => have := letterAtEntry_bounds hne h; omega


end SymPlGH.Paper.Section14Composite
