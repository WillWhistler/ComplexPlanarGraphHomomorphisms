module

public import SymPlGH.Evaluation.Odd.Record.Piece.PieceStrandChart
public import SymPlGH.Evaluation.Odd.Record.PlaceCutBridge

@[expose] public section

attribute [local simp] Function.swap

/-!
# The position of a selected piece on a record letter from the position of its place (Lemma 15.17)

Lemma 15.17 (both ends of a letter carry one position of `Z`; the opened reader of a slot is the opened
projection of the place of the slot).

The value of the reader of a piece is the opened projection `Θ` on `R × (Y₁ × Y₂)` reindexed along `1 × g`, `g` the
matching of the coordinates of the base letter with the opened pair; the reading `U` of the map of the piece composed
with the matching is the identification of the opened pair with the record pair word, `U E_g = (A ⊗ B)` reindexed. A
cut `C` of a point on the first letter of the pair with `(1 ⊗ (C ⊗ 1)) Θ = s Θ` is then the position projection
`A C Aᴴ` of the first record letter on the whole chart of the piece
(`RecordDatum.wordMatChart_piece_letterPosition`), the premise `hpos` of the selector reading on the whole chart.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- The matrix of `1 × g` is `1 ⊗ E_g`. -/
theorem coordMatchMat_prodCongr {α β γ : Type} [Fintype α] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (g : β ≃ γ) : coordMatchMat (Equiv.prodCongr (Equiv.refl α) g) =
      (1 : Matrix α α ℂ) ⊗ₖ coordMatchMat g := by
  ext p q
  simp only [coordMatchMat, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Equiv.prodCongr_apply,
    Equiv.coe_refl, Prod.map, id, Prod.ext_iff]
  split_ifs <;> simp_all

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
