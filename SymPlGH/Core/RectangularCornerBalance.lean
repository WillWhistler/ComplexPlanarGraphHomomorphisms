module

public import Mathlib.LinearAlgebra.Matrix.Bilinear
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Pairwise
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Action.FunLike
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.CharZero
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.ToFun
public import Mathlib.Tactic.TypeStar

/-!
# Balanced tensor products of rectangular matrix corners

The balanced tensor product is the ordinary scalar tensor
product modulo movement of a middle square matrix.
Multiplication respects that relation by associativity.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical TensorProduct

variable {F U V W : Type*} [Field F] [Fintype V]

/-- The balancing relations for the two rectangular corners. -/
def matrixCornerBalance : Submodule F (Matrix U V F ⊗[F] Matrix V W F) :=
  Submodule.span F {x | ∃ (L : Matrix U V F) (M : Matrix V V F) (R : Matrix V W F),
    x = (L * M) ⊗ₜ[F] R - L ⊗ₜ[F] (M * R)}

/-- Rectangular corners balanced over their middle matrix algebra. -/
abbrev BalancedMatrixCorner (F U V W : Type*) [Field F] [Fintype V] :=
  (Matrix U V F ⊗[F] Matrix V W F) ⧸ (matrixCornerBalance (F := F) (U := U) (V := V) (W := W))

local notation "D" => matrixCornerBalance (F := F) (U := U) (V := V) (W := W)
local notation "Q" => BalancedMatrixCorner F U V W

/-- The simple tensor in the balanced corner. -/
def matrixCornerTmul (L : Matrix U V F) (R : Matrix V W F) : Q :=
  Submodule.mkQ D (L ⊗ₜ[F] R)

/-- A middle factor can be moved across a simple tensor. -/
theorem matrixCornerTmul_balance (L : Matrix U V F) (M : Matrix V V F) (R : Matrix V W F) :
    matrixCornerTmul (L * M) R = matrixCornerTmul L (M * R) := by
  unfold matrixCornerTmul
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  exact Submodule.subset_span ⟨L, M, R, rfl⟩

/-- The linear map given by multiplication of balanced corners. -/
def matrixCornerMultiply : Q →ₗ[F] Matrix U W F :=
  Submodule.liftQ D (TensorProduct.lift (mulLinearMap F)) (by
    apply Submodule.span_le.mpr
    rintro _ ⟨L, M, R, rfl⟩
    change (TensorProduct.lift (mulLinearMap F) :
      (Matrix U V F ⊗[F] Matrix V W F) →ₗ[F] Matrix U W F)
      ((L * M) ⊗ₜ[F] R - L ⊗ₜ[F] (M * R)) = 0
    rw [map_sub, TensorProduct.lift.tmul, TensorProduct.lift.tmul]
    change (L * M) * R - L * (M * R) = 0
    rw [Matrix.mul_assoc, sub_self])

/-- Corner multiplication of the corner tensor of `L` and `R` is the product `L * R`. -/
@[simp]
theorem matrixCornerMultiply_tmul (L : Matrix U V F) (R : Matrix V W F) :
    matrixCornerMultiply (matrixCornerTmul L R) = L * R := by
  change (TensorProduct.lift (mulLinearMap F) :
      (Matrix U V F ⊗[F] Matrix V W F) →ₗ[F] Matrix U W F) (L ⊗ₜ[F] R) = _
  rw [TensorProduct.lift.tmul]
  rfl

end SymPlGH.CopyPartition
