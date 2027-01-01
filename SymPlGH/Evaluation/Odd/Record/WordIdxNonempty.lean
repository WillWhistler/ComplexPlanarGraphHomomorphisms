module

public import SymPlGH.Evaluation.Odd.Record.Words

/-!
# A word of letters of positive dimensions has a coordinate

The coordinates of a word are the tuples of coordinates of its letters, so a word has one when every letter has a
positive dimension (`wordIdx_nonempty_of_pos`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

/-- A word of letters of positive dimensions has a coordinate. -/
theorem wordIdx_nonempty_of_pos {n : ℕ} {dim : Fin n → ℕ} (h : ∀ a, 0 < dim a) :
    ∀ w : List (Fin n), Nonempty (WordIdx dim w)
  | [] => ⟨()⟩
  | a :: w => ⟨(⟨0, h a⟩, (wordIdx_nonempty_of_pos h w).some)⟩

end SymPlGH.Evaluation.Odd.Record
