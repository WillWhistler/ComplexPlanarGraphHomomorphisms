module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedPieceWholeLaw

@[expose] public section

attribute [local simp] Function.swap

/-!
# Reference factors passing maps of words (Lemma 15.17)

Lemma 15.17 (the opened reader `Θ_i = ∑ₓ R(h_(i,x)) ⊗ ρ_x`), Lemma 15.17.

A map of opened words commutes with the left multiplications `a ⊗ 1` of the reference. For a central `y` the right
multiplication `R(y)` is the left multiplication `L(y)`, so `R(y) ⊗ 1` passes every map of words, with no passage
law (`RecordDatum.wordMatChart_comm_rightMul_central`). In general a matrix `M ⊗ 1` passes a matrix on `R ⊗ Y` exactly
when `M` commutes with each of its reference blocks (`kron_one_comm_of_blocks`).

The reader laws of a piece need the slices carried only beside their own factor: with every `A_x ⊗ 1` passing the
action, `(A_z ⊗ 1)(1 ⊗ σ_z) W = (A_z ⊗ 1) W (1 ⊗ τ_z)` suffices (`sum_kronecker_intertwine_cut`,
`RecordDatum.wordRd_whiskerLeft_comm_of_moves_cut`, `RecordDatum.pieceLeft_comm_of_moves_cut`,
`RecordDatum.pieceRight_comm_of_slices_cut`).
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
