module

public import SymPlGH.Problem.Ordinary.OrdinaryHalfPassage
public import SymPlGH.Problem.Ordinary.OrdinaryThreeSlotTrace
public import SymPlGH.Problem.Ordinary.OrdinaryCodeGramPowers
public import SymPlGH.Core.Finite.FiniteAnchoredRangeTransport

/-!
# The ordinary transported range and its physical marginal

The placed half-passage and its graph adjoint move the original
pair projection. The single surviving carrier is traced with the
ordinary equality path. The carrier-last coordinates below are an
arithmetic reindexing of that cut, with its exact dimension factor.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open SymPlGH CopyPartition
open scoped Matrix Classical Kronecker

variable {C K : Type} [Fintype C] [Field K] [DecidableEq C]

local notation "Pair" => C × C
local notation "One" => Fin 1 → C

variable {L : OrderedTensorLibrary C K} {embed : K →+* ℂ} [Nonempty C]

variable {M : Matrix C C K}

omit [Nonempty C] in
/-- Finite rays at the ordinary four-port word control all powers
of a calibrated pair placement with its original port numbering. -/
theorem PlacedRectangular.finite_pairPowerRays (Q : Matrix Pair Pair ℂ)
    (F : PlacedRectangular L embed (Q.submatrix (finTwoArrowEquiv C) (finTwoArrowEquiv C)))
    (finite : (projectiveRay K '' L.values 4).Finite) :
    (Set.range fun n : ℕ => projectiveRay ℂ (Q^(n+1))).Finite := by
  let e := finTwoArrowEquiv C
  let i := Equiv.refl Pair
  let J : Matrix (Fin 2 → C) Pair ℂ := (1 : Matrix Pair Pair ℂ).submatrix e i
  have iso : Jᴴ * J = 1 := by
    dsimp only [J]
    rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one,
      Matrix.submatrix_mul_equiv, Matrix.one_mul, Matrix.submatrix_one_equiv]
  have chart : J * Q * Jᴴ = Q.submatrix e e := by
    dsimp only [J]
    rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one]
    change (1 : Matrix Pair Pair ℂ).submatrix e i * Q.submatrix i i *
      (1 : Matrix Pair Pair ℂ).submatrix i e = _
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.one_mul, Matrix.mul_one]
  apply OrderedTensorLibrary.Rectangular.finite_supportedPowerRays F.actual embed J iso Q F.scale F.nonzero _ finite
  rw [chart]
  exact F.read

omit [Nonempty C] in
/-- Finite rays at the ordinary cut give the powers of the same
normalized pair table. -/
theorem OrdinaryScaledPlacement.finite_pairPowerRays
    {tables : Set (Matrix C C K)} (Q : Matrix Pair Pair ℂ)
    (F : OrdinaryScaledPlacement tables embed (Q.submatrix (finTwoArrowEquiv C) (finTwoArrowEquiv C)))
    (finite : (projectiveRay K '' orderedBoundaryGraphValues tables 4).Finite) :
    (Set.range fun n : ℕ => projectiveRay ℂ (Q^(n+1))).Finite :=
  PlacedRectangular.finite_pairPowerRays Q F finite

end SymPlGH
