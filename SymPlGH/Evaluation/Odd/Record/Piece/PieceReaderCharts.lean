module

public import SymPlGH.Evaluation.Odd.Record.WordPieceCharts

@[expose] public section

attribute [local simp] Function.swap

/-!
# The chart of the reader of a slot piece as a sum over the points of the code (Lemma 15.17)

Lemma 15.17 (the opened reader of a slot is `Θ_i = ∑ₓ R(h_(i,x)) ⊗ ρ_x`).

When the reader of a letter at a slot is, in `ℂ`, the action reader `∑ₓ A_x ⊗ ρ_x` with its letter coordinates
matched to the coordinates `Z` of the points by `e`, its opened reader is read at the unit as
`∑ₓ A_x ⊗ ρ_x` reindexed along `e` (`RecordDatum.unitValC_oreader_sum`), and so is the reader carried to the datum
with the wire letters, reindexed through the coordinates of the embedded letter
(`RecordDatum.unitValC_adjoinWire_oreader_sum`). With the cut by a central element selecting one point, a slot piece
carried to a pair word by a map read as `1 ⊗ U` is read as `(L_z A_x₀) ⊗ (U' ρ_x₀ U'†)` with `U' = U E_e` for the
permutation isometry `E_e` of the reindexing (`RecordDatum.wordMatChart_slotPiece`), the J1 form of
`RankedReaders.piece_diagL_kron`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The opened reader of a letter whose reader is an action reader** is read at the unit as the action reader
reindexed along the coordinates of the letter. -/
theorem unitValC_oreader_sum (a : Fin R.letters) (i : Fin (R.readerCount a)) {Z X : Type} [Fintype Z]
    [DecidableEq Z] [Fintype X] (A : X → Matrix R.Reg R.Reg ℂ) (ρ : X → Matrix Z Z ℂ) (e : Fin (R.letterDim a) ≃ Z)
    (h : (R.reader a i).map L.complexEmbedding =
      (∑ x, A x ⊗ₖ ρ x).submatrix (Equiv.prodCongr (Equiv.refl _) e) (Equiv.prodCongr (Equiv.refl _) e)) :
    R.unitValC laws (oreader laws a i) =
      ∑ x, A x ⊗ₖ (ρ x).submatrix ((Equiv.prodPUnit _).trans e) ((Equiv.prodPUnit _).trans e) := by
  rw [unitValC_oreader, wordReader, ← Matrix.submatrix_map, h, Matrix.submatrix_submatrix,
    ← sum_kron_submatrix A ρ ((Equiv.prodPUnit _).trans e)]
  rfl

/-- **The opened reader carried to the datum with the wire letters** is read at the unit as the action reader
reindexed through the coordinates of the embedded letter. -/
theorem unitValC_adjoinWire_oreader_sum {W : R.WireLetters} (hW : W.Laws) (a : Fin R.letters)
    (i : Fin (R.readerCount a)) {Z X : Type} [Fintype Z] [DecidableEq Z] [Fintype X] (A : X → Matrix R.Reg R.Reg ℂ)
    (ρ : X → Matrix Z Z ℂ) (e : Fin (R.letterDim a) ≃ Z)
    (h : (R.reader a i).map L.complexEmbedding =
      (∑ x, A x ⊗ₖ ρ x).submatrix (Equiv.prodCongr (Equiv.refl _) e) (Equiv.prodCongr (Equiv.refl _) e)) :
    (R.adjoinWire W).unitValC (adjoinWire_laws laws hW) (adjoinWireMap W [a] [a] (oreader laws a i)) =
      ∑ x, A x ⊗ₖ (ρ x).submatrix ((W.wordEquiv [a]).symm.trans ((Equiv.prodPUnit _).trans e))
        ((W.wordEquiv [a]).symm.trans ((Equiv.prodPUnit _).trans e)) := by
  rw [unitValC_adjoinWire_map laws hW, unitValC_oreader_sum laws a i A ρ e h, sum_kron_submatrix]
  rfl

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
