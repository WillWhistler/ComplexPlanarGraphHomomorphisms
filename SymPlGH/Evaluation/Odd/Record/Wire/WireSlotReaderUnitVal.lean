module

public import SymPlGH.Evaluation.Odd.Record.Slot.SlotReaderUnitVal
public import SymPlGH.Evaluation.Odd.Record.Wire.WireSlotMates

/-!
# The readers of the slot pieces at the wire datum at the unit (Lemma 15.17)

Lemma 15.17 (the opened reader of a slot is `Θ_i = ∑ₓ R(h_(i,x)) ⊗ ρ_x`).

The reader of a piece at the wire datum (`wireSmReader`) of a slot piece at a letter with readers is read at the unit
as the action reader of the letter at the slot, up to a reindexing of the coordinates of the letter
(`RecordDatum.exists_unitValC_wireSmReader_slot`); at a letter without readers it is the action reader of the single
point with the unit (`RecordDatum.exists_unitValC_wireSmReader_none`).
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

/-- **The reader of a slot piece at a letter with readers, at the wire datum, is an action reader at the unit**: if the
reader of the letter at the slot is `∑ₓ A_x ⊗ ρ_x` reindexed, the reader of the piece is `∑ₓ A_x ⊗ ρ'_x`. -/
theorem exists_unitValC_wireSmReader_slot {W : R.WireLetters} (hW : W.Laws) (p : Fin R.slotMatePieces)
    (s : R.SlotPiece) (hp : R.slotMateEquiv.symm p = Sum.inl s) (hs : s.2.val < R.readerCount s.1)
    {Z χ : Type} [Fintype Z] [DecidableEq Z] [Fintype χ]
    (A : χ → Matrix R.Reg R.Reg ℂ) (ρ : χ → Matrix Z Z ℂ) (e : Fin (R.letterDim s.1) ≃ Z)
    (h : (R.reader s.1 ⟨s.2.val, hs⟩).map L.complexEmbedding =
      (∑ x, A x ⊗ₖ ρ x).submatrix (Equiv.prodCongr (Equiv.refl _) e) (Equiv.prodCongr (Equiv.refl _) e)) :
    ∃ ρ' : χ → Matrix (WordIdx (R.adjoinWire W).letterDim [wemb (R.smBase p)])
        (WordIdx (R.adjoinWire W).letterDim [wemb (R.smBase p)]) ℂ,
      (R.adjoinWire W).unitValC (adjoinWire_laws laws hW) (wireSmReader W laws p) = ∑ x, A x ⊗ₖ ρ' x := by
  have key : ∀ y : R.SlotMatePiece, y = Sum.inl s →
      ∃ ρ' : χ → Matrix (WordIdx (R.adjoinWire W).letterDim [wemb (R.smBaseOf y)])
          (WordIdx (R.adjoinWire W).letterDim [wemb (R.smBaseOf y)]) ℂ,
        (R.adjoinWire W).unitValC (adjoinWire_laws laws hW)
          (adjoinWireMap W [R.smBaseOf y] [R.smBaseOf y] (readerOfSlotMate laws y)) = ∑ x, A x ⊗ₖ ρ' x := by
    intro y hy
    subst hy
    exact ⟨_, unitValC_adjoinWire_readerOfSlot_sum laws hW s hs A ρ e h⟩
  exact key _ hp

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
