module

public import SymPlGH.Paper.Section14PlusWrapSplit

/-! The number of intermediate blocks in the bounded iteration. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14Record


theorem cutBefore_after_le (m : ℕ) (xs : List ℕ) :
    (cutBefore m xs).length + (cutAfter m xs).length ≤ xs.length := by
  simp only [cutBefore, cutAfter, List.length_map]
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rcases lt_trichotomy a m with h|h|h
    · simp only [List.filter_cons, decide_eq_true_eq, h, not_lt_of_ge h.le, ↓reduceIte,
        List.length_cons]
      omega
    · subst a
      simp only [List.filter_cons, decide_eq_true_eq, lt_self_iff_false, ↓reduceIte, List.length_cons]
      omega
    · simp only [List.filter_cons, decide_eq_true_eq, h, not_lt_of_ge h.le, ↓reduceIte,
        List.length_cons]
      omega

theorem cutLayer_length_le (db : CutDB) (f : ℕ) (z : CutJob) :
    (cutLayer db f z).length ≤ 1 + f * z.2.2.length := by
  induction f generalizing z with
  | zero => simp [cutLayer]
  | succ f ih =>
    rw [cutLayer]
    have hsingle (j : CutJob) (he : j.2.2 = z.2.2) :
        (cutLayer db f j).length ≤ 1 + (f+1) * z.2.2.length := by
      have h := ih j
      rw [he] at h
      rw [Nat.succ_mul]
      omega
    simp only [cutChildren]
    split
    · rename_i h
      have hc : 0 < z.2.2.length := by
        obtain ⟨c, hc, -⟩ := List.any_eq_true.mp h
        exact List.length_pos_of_mem hc
      have hpair (p q : ℕ × Bool) (a a' : Occ) (m : ℕ) :
          (cutLayer db f (p, a, cutBefore m z.2.2) ++ cutLayer db f (q, a', cutAfter m z.2.2)).length ≤
            1 + (f + 1) * z.2.2.length := by
        rw [List.length_append, Nat.succ_mul]
        refine (Nat.add_le_add (ih _) (ih _)).trans ?_
        have hmul := Nat.mul_le_mul_left f (cutBefore_after_le m z.2.2)
        rw [Nat.mul_add] at hmul
        dsimp only
        omega
      cases db.1.getD z.1.1 .empty with
      | empty | letter | dual =>
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        exact hsingle _ rfl
      | cat =>
        cases hb : z.1.2 <;> simp only [Bool.false_eq_true, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil] <;>
          exact hpair _ _ _ _ _
    · simpa using hsingle z rfl

end SymPlGH.Paper.Section14Composite
