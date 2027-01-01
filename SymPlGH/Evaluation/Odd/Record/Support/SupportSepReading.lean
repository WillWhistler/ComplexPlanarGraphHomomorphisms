module

public import SymPlGH.Evaluation.Odd.Record.Support.SupportSizes
public import SymPlGH.Evaluation.Odd.Record.VerLetterMatrix

/-!
# Separability of a letter algebra from a standard matrix reading

Lemma 15.17 (the algebra `H_Y` of a selected piece `Y` is a matrix superalgebra `End(S_Y)`,
graded-simple in every verifying component), Lemma 15.21 (the separability
tensor).

* `FinSuperStarAlgebra.gradedSimple_of_matrixMul`: a finite `*`-superalgebra whose product is, through a unitary, the
  matrix product of `M_r` is graded-simple. A nonzero element `x` of a two-sided ideal has a nonzero matrix entry
  `P_ab`; then `E_ia x E_bj = P_ab E_ij` lies in the ideal for all `i`, `j`, so the ideal is everything. The parity
  plays no role: `M_r` is simple.
* `sepConst_eq_one`: for an algebra object with the left unit law, loop `μ^† μ = δ` and unit norm `η η^† = δ`,
  `δ ≠ 0`, the constant of a separability equation `sepMor = c η^† η` is one: both sides send `η` to `δ η`.
* `VWord.letterSeparable_of_matrixReading`: a letter algebra with the Frobenius laws, the closure law and a standard
  matrix reading is separable (Lemma 15.17).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra

open _root_.Matrix SymPlGH.Evaluation.Odd.Record
open scoped Kronecker

variable (B : FinSuperStarAlgebra)

end SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.Evaluation.Symmetric SymPlGH.Algebra.SuperStar

universe u v

section Abstract

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] (d : MonoidalDagger C)

end Abstract

section Letters

open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum Idempotents
open SymPlGH.ComplexDagger SymPlGH.CompactOpening
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Sharp
  SymPlGH.Decision.Spaces.Pair SymPlGH.Tensor.Symmetry

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear IdempotentCompletion.symmetric

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace VWord

variable {D : VComponent laws} {H : CrossingLaws D} (ω : UnitarySuperFibre (Ranges H) (rangesDagger H))
  {a : Fin D.G.pieces}

end VWord

end Letters

end SymPlGH.Evaluation.Odd.Record
