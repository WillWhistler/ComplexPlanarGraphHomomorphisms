module

public import SymPlGH.Evaluation.Odd.Record.Piece.PieceReaderCharts
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotMatePieces

/-!
# The readers of the slot pieces at the unit (Lemma 15.17)

Lemma 15.17 (the opened reader of a slot is `Θ_i = ∑ₓ R(h_(i,x)) ⊗ ρ_x`).

The reader of a slot piece carried to the datum with the wire letters is read at the unit as the action reader of its
letter at the slot, reindexed through the coordinates of the embedded letter, when the letter has readers
(`RecordDatum.unitValC_adjoinWire_readerOfSlot_sum`), and as the identity otherwise
(`RecordDatum.unitValC_adjoinWire_readerOfSlot_none`); the identity is the action reader of the single point with the
unit (`RecordDatum.one_eq_sum_rightMul_unit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The reader of a slot piece at a letter with readers, carried to the datum with the wire letters, is read at the
unit as the action reader of the letter at the slot**, reindexed through the coordinates of the embedded letter. -/
theorem unitValC_adjoinWire_readerOfSlot_sum {W : R.WireLetters} (hW : W.Laws) (s : R.SlotPiece)
    (hs : s.2.val < R.readerCount s.1) {Z χ : Type} [Fintype Z] [DecidableEq Z] [Fintype χ]
    (A : χ → Matrix R.Reg R.Reg ℂ) (ρ : χ → Matrix Z Z ℂ) (e : Fin (R.letterDim s.1) ≃ Z)
    (h : (R.reader s.1 ⟨s.2.val, hs⟩).map L.complexEmbedding =
      (∑ x, A x ⊗ₖ ρ x).submatrix (Equiv.prodCongr (Equiv.refl _) e) (Equiv.prodCongr (Equiv.refl _) e)) :
    (R.adjoinWire W).unitValC (adjoinWire_laws laws hW) (adjoinWireMap W [s.1] [s.1] (readerOfSlot laws s)) =
      ∑ x, A x ⊗ₖ (ρ x).submatrix ((W.wordEquiv [s.1]).symm.trans ((Equiv.prodPUnit _).trans e))
        ((W.wordEquiv [s.1]).symm.trans ((Equiv.prodPUnit _).trans e)) := by
  unfold readerOfSlot
  rw [dite_eq_left hs]
  exact unitValC_adjoinWire_oreader_sum laws hW s.1 _ A ρ e h

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
