module

public import SymPlGH.Paper.Section15PiecesChartActHom
public import SymPlGH.Paper.Section15StepsBundlesLiftTauLaws

/-!
# Adjoints under unitary passages
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Classical
open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

open SymPlGH.Evaluation.Odd.Codes
open scoped ComplexOrder

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

/-- Adjoints of maps passed by two unitary passages are again passed. -/
theorem chart_block_adjoint (Q : Matrix (X × Z) (Z × X) ℂ)
    (P : Matrix (Y × Z) (Z × Y) ℂ) (M : Matrix Y X ℂ)
    (hQ : Q * Qᴴ = 1) (hP : Pᴴ * P = 1)
    (h : ∀ a b, passageBlock P a b * M = M * passageBlock Q a b) (a b : Z) :
    passageBlock Q a b * Mᴴ = Mᴴ * passageBlock P a b := by
  refine (commutesPass_iff_block P Q Mᴴ).mp ?_ a b
  have g := (commutesPass_iff_block Q P M).mpr h
  unfold CommutesPass at g ⊢
  have r := congrArg Matrix.conjTranspose g
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one] at r
  have e := congrArg (fun A => Q * A * P) r
  rw [Matrix.mul_assoc Q _ P, Matrix.mul_assoc _ Pᴴ P, hP, Matrix.mul_one, ← Matrix.mul_assoc Q Qᴴ, hQ,
    Matrix.one_mul] at e
  exact e
end SymPlGH.Paper.Section15Steps

