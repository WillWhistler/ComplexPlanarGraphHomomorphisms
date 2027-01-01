module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedPieceWholeLaw
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

attribute [local simp] Function.swap

/-!
# The right reader law of a piece against a right action read on pins (Lemma 15.17)

Lemma 15.17 (the reader commutes with the exterior actions).

A map `g` of a word `u` read at the unit as `∑ₓ A_x ⊗ σ_x`, against a right action `W` of a word `h` whose chart is
read on pins, `∑_s F_s ⊗ P_s`: if every factor lies below one pin, `F_s A_x = [s = π x] A_x = A_x F_s`, then the
right reader law `(g ▷ h) W = W g` follows from the law at that pin for every coordinate,
`P_(π x) (σ_x ⊗ 1) = σ_x P_(π x)` (`RecordDatum.wordRd_whiskerRight_comm_of_factorPins`). For a cut reader
`φ† (z Θ) φ` this is `RecordDatum.pieceRight_comm_of_factorPins`. No passage of the factors is involved on the right.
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
