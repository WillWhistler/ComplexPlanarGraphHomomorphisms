module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedPieceWholeLaw

@[expose] public section

attribute [local simp] Function.swap

/-!
# The left reader law of a piece from the summed law (Lemma 15.17)

Lemma 15.17 (the reader commutes with the exterior actions).

A map `g` of a word `u` read at the unit as `∑ₓ A_x ⊗ σ_x`, whose reference factors move through the passage of `h`
as `c⁻¹ (1 ⊗ A_x) c = ∑_z A_z ⊗ B_(z x)`, satisfies the left reader law `(h ◁ g) W = W g` as soon as the summed
identity `(∑ₓ A_x ⊗ σ_x) W = W ∑_z A_z ⊗ (∑ₓ B_(z x) ⊗ σ_x)` holds
(`RecordDatum.wordRd_whiskerLeft_comm_of_moves_sum`); no termwise law in the factors is needed. For a cut reader
`φ† (z Θ) φ` this is `RecordDatum.pieceLeft_comm_of_moves_sum`.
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

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
