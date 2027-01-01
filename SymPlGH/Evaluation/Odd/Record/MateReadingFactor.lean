module

public import SymPlGH.Evaluation.Odd.Record.ReaderCorner
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.Complex.Basic
public import SymPlGH.Evaluation.Odd.Record.Snake

@[expose] public section

attribute [local simp] Function.swap

/-!
# The matrices of the mate of an action reader split along the legs (Section 15)

See Section 15.

The matrices of the mate of an action reader with matrices `ρ_x` whose points pass the dual letter by `B` are
`ρ^∨_z = Σ_x T(ρ_x) B(z, x)`, with the turn `T(A) = (Cap A Cup)ᵀ` by the cap and the cup of the letter
(`RecordDatum.mateRho_eq_turn`). When the cup and the cap compose to the identity (the snake identities,
`RecordDatum.cupLetterM_mul_capLetterM`), the reader matrices split along an
equivalence `e` separating the centre leg (`ρ_x = ρ_o((e x).1) ρ_Z((e x).2)`), the dual passage splits likewise and the
turned centre parts commute with the turned outer parts times the outer passage, the mate matrices are the product of
an outer and a centre factor (`RecordDatum.mateRho_factor`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

variable (R) in
/-- The cap of a letter as a matrix from the coordinates of the dual letter to those of the letter. -/
def capLetterM (b : Fin R.letters) : Matrix (Fin (R.letterDim (R.dual b))) (Fin (R.letterDim b)) ℂ :=
  Matrix.of fun xb x₁ => L.complexEmbedding (R.cap b () (xb, (x₁, ())))

variable (R) in
/-- The cup of a letter as a matrix from the coordinates of the letter to those of the dual letter. -/
def cupLetterM (b : Fin R.letters) : Matrix (Fin (R.letterDim b)) (Fin (R.letterDim (R.dual b))) ℂ :=
  Matrix.of fun x₂ p => L.complexEmbedding (R.cup b (x₂, (p, ())) ())

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
