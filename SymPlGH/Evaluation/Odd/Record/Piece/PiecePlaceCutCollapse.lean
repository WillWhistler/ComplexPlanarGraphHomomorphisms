module

public import SymPlGH.Evaluation.Odd.Record.Piece.PiecePlaceCutSandwich
public import SymPlGH.Evaluation.Odd.Record.RecordChainRead
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftCentre
public import SymPlGH.Evaluation.Odd.Fine.CarrierOpening
public import SymPlGH.Evaluation.Odd.Record.VerificationComponent

@[expose] public section

attribute [local simp] Function.swap

/-!
# A refined piece sandwiched by the place cuts of its position, read on the points of its pins (Lemmas 15.16 and 15.17)

Lemma 15.16 (the centre cut), Lemma 15.17.

Let `M = ∑_(((h_L, h_R), λ), z) (a_(h_L) b_(h_R) r_λ r^Z_z) ⊗ (α_(h_L) β_(h_R) act_λ ρ^Z_z)` be the reader of a refined
piece, with `a`, `b` the images of the points of the two old codes at the places of its position and `α`, `β` their
slices. The product `D = D^L D^R` of the place cuts fixes `D^L D^R Z Θ` on both sides when `D^L`, `D^R` are
idempotents commuting with each other, with `Z` and with `Θ` (`RecordDatum.refined_fixed`). When `M` is fixed by `D`,
the images and the slices are orthogonal idempotents commuting across the two places, the centre images commute with
the images and the centre slices with the products of the slices, and the slices `act_λ` are block diagonal in the
points of the place pair, `M` is the sum over `(p, (λ, z))` of
`(a_p b_p r_λ a_p b_p r^Z_z) ⊗ (α_p β_p act_λ α_p β_p ρ^Z_z)` (`RecordDatum.placeCut_sandwich_reading`).

A sandwiched factor `R(1 a) R(1 b) R(c j) (R(1 a) R(1 b)) R(1 z)` with `c` central is the right multiplication
`R(c · sandPoint a b j z)` (`RecordDatum.sandwich_rightMul`), and the matrix `U` of an isometric reading `φ`,
`φ† φ = 1` read as `1 ⊗ U`, is an isometry (`RecordDatum.conjTranspose_mul_of_iso`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

section Collapse

variable {ι W P Λ Z : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] [Fintype P] [DecidableEq P]
  [Fintype Λ] [Fintype Z]

end Collapse

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
