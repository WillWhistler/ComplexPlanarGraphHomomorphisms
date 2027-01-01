module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedTwoSlot

/-!
# Moving the cut by a range through a successive passage (Lemma 13.19)

See Lemma 13.19.

When the first passage keeps a range `E` of the base, the cut of a successive passage by `E` at its input is the
successive passage with the cut at the input of the second passage (`successiveCarrierPassage_cut_second`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

variable {U X Y : Type} [Fintype U] [DecidableEq U] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- **The cut at the input of a successive passage moves to the second passage** when the first keeps the range. -/
theorem successiveCarrierPassage_cut_second (l : Matrix (X × U) (U × X) ℂ) (r : Matrix (Y × U) (U × Y) ℂ)
    (E : Matrix U U ℂ) (hl : MatrixPassNatural l l E) :
    successiveCarrierPassage l r * (E ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)) =
      successiveCarrierPassage l (r * (E ⊗ₖ (1 : Matrix Y Y ℂ))) := by
  rw [successiveCarrierPassage_mul_kron, show l * (E ⊗ₖ (1 : Matrix X X ℂ)) = ((1 : Matrix X X ℂ) ⊗ₖ E) * l from hl,
    successiveCarrierPassage_kron_mul]

end SymPlGH.Evaluation.Odd.Record
