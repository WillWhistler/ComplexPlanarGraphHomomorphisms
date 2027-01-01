module

public import SymPlGH.Paper.Section15PiecesChart1572
public import SymPlGH.Paper.Section15PrintedFamilyPartialTrace

/-!
# Closing the doubled wire of the chart action
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Classical
open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Fine
open scoped Kronecker Matrix

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option autoImplicit false
/-- Apply the chart action on the right of an unaltered wire. -/
def chartActBeside (U : Type) [DecidableEq U] {H Y : Type}
    (B : Matrix Y (H × Y) ℂ) : Matrix (U × Y) ((U × H) × Y) ℂ :=
  ((1 : Matrix U U ℂ) ⊗ₖ B).submatrix id (Equiv.prodAssoc U H Y)

/-- The Gram obtained by closing the doubled wire in the chart action
with the piece operator inserted between the action and its adjoint. -/
def chartClosedGram {U H Y : Type} [Fintype U] [DecidableEq U] [Fintype Y]
    (B : Matrix Y (H × Y) ℂ) (F : Matrix (U × Y) (U × Y) ℂ) :
    Matrix (U × H) (U × H) ℂ :=
  Codes.ptrR ((chartActBeside U B)ᴴ * F * chartActBeside U B)

theorem chartActBeside_apply {U H Y : Type} [DecidableEq U] (B : Matrix Y (H × Y) ℂ)
    (i : U) (v : Y) (j : U) (h : H) (w : Y) :
    chartActBeside U B (i,v) ((j,h),w) = if i = j then B v (h,w) else 0 := by
  change (1 : Matrix U U ℂ) i j * B v (h,w) = _
  rw [Matrix.one_apply, ite_mul, one_mul, zero_mul]
end SymPlGH.Paper.Section15Steps

