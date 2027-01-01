module

public import SymPlGH.Evaluation.Odd.Record.VerLetterDim
public import SymPlGH.Algebra.SuperStar.MatrixChartParity
public import SymPlGH.Evaluation.Symmetric.SuperLoop

/-!
# Charts of the letter algebras from their laws (Section 15)

Lemma 15.17 (the algebra H_Y := Y Y^v of a selected piece Y is graded-simple in every verifying component under p,
and it is a matrix superalgebra End(S_Y) with dim S_Y = d_B; the left
and right dimensions of Y are d_B, so they have one type, since n^2 = 2 n'^2 has no solution; the rank-one projection
onto eta / |eta| is the separability tensor of X; the chart of the algebra of a piece).

The letter algebra `H_a` on the range `X[a]` of a letter has a chart (`VWord.LetterChart`) in every unitary
super fibre `ω` when it satisfies four laws, all equations of the verification category:

* the Frobenius laws with loop `spin a` (`LetterFrobenius H a (spin a)`: the left and right dimensions of
  the piece are `d_B = dim S_Y`);
* equal positive closures of its Frobenius cup (`LetterClosure`: the positive bends are standard), which
  give `n(X[a]) = (spin a)²` (`letter_dim_of_closure`);
* the separability law (`LetterSeparable`): the separability morphism is a multiple of the projection onto
  the unit, which is graded simplicity in the fibre (`gradedSimple_iff_sepMor`);
* the super loop (`LetterSuperLoop`): the Frobenius cup closed through the symmetry is the square of the
  superdimension of the spin parities `parity a`; in every fibre it is the trace of the parity of the letter
  (`trace_γ_of_superLoop`, `LetterParityTrace`).

The standard reading of `H_a` is then graded-simple of dimension `(spin a)²`, hence of matrix type with a
unitary chart (`exists_matrixChart`), and the trace of the parity fixes the parities of the spin space up to
order and reversal (`MatrixChart.ofTrace`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Idempotents Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.Evaluation.Symmetric OrderedCoordinateMatrix
open SymPlGH.Algebra.SuperStar (FinSuperStarAlgebra MatrixChart exists_matrixChart)
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Sharp
  SymPlGH.Decision.Spaces.Pair SymPlGH.Tensor.Symmetry

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear IdempotentCompletion.symmetric

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace VWord

variable {D : VComponent laws}

/-- **The separability law of a letter algebra** (Lemmas 15.21 and 15.17): the separability morphism of the
product and unit of `H_a` (the cup on the left, the symmetry of its second leg with the input, two products)
is a multiple of `η^† ≫ η`, the rank-one map onto the unit line. -/
def LetterSeparable (H : CrossingLaws D) (a : Fin D.G.pieces) : Prop :=
  ∃ c : ℂ, sepMor (rangesDagger H) (letterMul H a) (letterUnit H a) =
    c • ((rangesDagger H).adjoint (letterUnit H a) ≫ letterUnit H a)

variable {H : CrossingLaws D} (ω : UnitarySuperFibre (Ranges H) (rangesDagger H)) {a : Fin D.G.pieces} {d : ℝ}

/-- **The standard letter algebra is graded-simple** under the separability law (Lemma 15.17). -/
theorem letterAlgebra_gradedSimple (F : LetterFrobenius H a d) (hdim : (ω.n (X H [a]) : ℂ) = (d : ℂ) ^ 2)
    (hsep : LetterSeparable H a) : (letterAlgebra ω F hdim).GradedSimple :=
  (ω.gradedSimple_iff_sepMor (letterMul H a) (letterUnit H a) (letterAlgebra ω F hdim) rfl
    (fun k i j => by rw [letterAlgebra_m, mRead_eq]; rfl)
    (fun k => by rw [letterAlgebra_u, uRead_eq]; rfl)
    (fun k l => by rw [letterAlgebra_γ]; rfl)).mpr hsep

variable {D : VComponent laws}

end VWord

end SymPlGH.Evaluation.Odd.Record
