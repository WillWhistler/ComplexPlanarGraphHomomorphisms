module

public import SymPlGH.Evaluation.Odd.Record.Piece.PieceStrandChart
public import SymPlGH.Evaluation.Odd.Record.PlaceCutBridge

@[expose] public section

attribute [local simp] Function.swap

/-!
# An action on a selected piece read through the place of the piece (Lemma 15.17)

Lemma 15.17 (the point `λ` of the opened `J` at a place is a character; its opened
projection `Θ` is the averaging projection of the `T_g`; reading the diagonal at the common reference:
`κ(j_i ⊗ x) = x p_i`).

The chart of a selected piece is `(L_z ⊗ 1) V Θ Vᴴ` on the opened strand (`RecordDatum.wordMatChart_piece_strand`). An
action `T` on the record pair word that commutes with `L_z ⊗ 1` and is carried by `V` to an action `G` on the opened
strand, `T V = V G`, acts on the piece through the place: if the place reads `G` as `G'`, `G Θ = G' Θ`, and `G'` is
carried back to a reference reading, `V G' = (E ⊗ 1) V` with `E ⊗ 1` commuting with `L_z ⊗ 1`, then
`T Φ(piece) = (E ⊗ 1) Φ(piece)` (`RecordDatum.wordMatChart_piece_opReading`): the operator premise `hop` of the
selector reading, with `E` the reference reading at the place of the piece.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

section Generic

variable {r w K : Type} [Fintype r] [DecidableEq r] [Fintype w] [DecidableEq w] [Fintype K] [DecidableEq K]

end Generic

section Strand

variable {r W W₁ W₂ Y₁ Y₂ : Type} [Fintype r] [DecidableEq r] [Fintype W] [DecidableEq W] [Fintype W₁]
  [DecidableEq W₁] [Fintype W₂] [DecidableEq W₂] [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]

end Strand

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
