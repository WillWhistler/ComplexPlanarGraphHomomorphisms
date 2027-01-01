module

public import SymPlGH.Core.FrobeniusPointAdjoint
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.WithTopology

/-!
# Central idempotents of a special dagger Frobenius algebra are self-adjoint

In a special dagger Frobenius algebra the left multiplications form a finite-dimensional
C*-algebra (`L_{a^*} = L_a^*`, `frobeniusLeftAction_adjoint_point`). For a central idempotent
`z`, `A = L_z` is a normal idempotent: it is also the right multiplication by `z`, which commutes
with every left multiplication, in particular with `A^* = L_{z^*}`. Then `W = A - A^* A` has
`W^* W = 0`, so `A = A^* A` is self-adjoint and `z^* = A^* η = A η = z`
(`frobeniusPointAdjoint_of_central_idem`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.CopyPartition

open Matrix
open scoped Kronecker

variable {X : Type*} [Fintype X] [DecidableEq X]

local notation "I" => (1 : Matrix X X ℂ)

/-- `(T ⊗ₖ 1) * insertRightUnit z = insertRightUnit z * T`: the right unit insertion intertwines `T
    ⊗ₖ 1` with `T`. -/
theorem kronecker_one_mul_insertRightUnit (T : Matrix X X ℂ) (z : Matrix X Unit ℂ) :
    (T ⊗ₖ I) * insertRightUnit z = insertRightUnit z * T := by
  ext ⟨x, y⟩ w
  simp only [insertRightUnit, Matrix.mul_apply, kronecker_apply, submatrix_apply, id, Matrix.one_apply,
    Fintype.sum_prod_type]
  simp [mul_ite, Finset.sum_ite_eq', Finset.sum_ite_eq, mul_comm]

open scoped ComplexOrder in
/-- **A central idempotent of a special dagger Frobenius algebra is self-adjoint.** -/
theorem frobeniusPointAdjoint_of_central_idem (m : Matrix X (X × X) ℂ) (η : Matrix X Unit ℂ)
    (laws : SpecialDaggerFrobeniusMatrix m η 1) (z : Matrix X Unit ℂ)
    (central : frobeniusLeftAction m z = m * insertRightUnit z)
    (idem : frobeniusLeftAction m z * frobeniusLeftAction m z = frobeniusLeftAction m z) :
    frobeniusPointAdjoint m η z = z := by
  set A := frobeniusLeftAction m z with hA
  have one_kron : (1 : Matrix X X ℂ) ⊗ₖ I = 1 := one_kronecker_one
  have adjA : frobeniusLeftAction m (frobeniusPointAdjoint m η z) = Aᴴ :=
    frobeniusLeftAction_adjoint_point z laws conjTranspose_one (Matrix.one_mul m)
      (by rw [one_kron, Matrix.mul_one]) (by rw [one_kron, Matrix.mul_one])
  have commute : ∀ b, frobeniusLeftAction m b * (m * insertRightUnit z) =
      (m * insertRightUnit z) * frobeniusLeftAction m b := by
    intro b
    have h : frobeniusLeftAction m b * m = m * (frobeniusLeftAction m b ⊗ₖ I) :=
      frobeniusLeftAction_intertwines m b laws.assoc
    rw [← Matrix.mul_assoc, h, Matrix.mul_assoc, kronecker_one_mul_insertRightUnit, Matrix.mul_assoc]
  have normal : A * Aᴴ = Aᴴ * A := by
    rw [← adjA, central]
    exact (commute _).symm
  have idemH : Aᴴ * Aᴴ = Aᴴ := by rw [← conjTranspose_mul, idem]
  set W := A - Aᴴ * A with hW
  have hWH : Wᴴ = Aᴴ - Aᴴ * A := by
    rw [hW, conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose]
  have expand : Wᴴ * W = Aᴴ * A - Aᴴ * Aᴴ * A - Aᴴ * (A * A) + Aᴴ * (A * Aᴴ) * A := by
    rw [hWH, hW]
    noncomm_ring
  have key : Aᴴ * (A * Aᴴ) * A = Aᴴ * A := by
    rw [normal, ← Matrix.mul_assoc, idemH, Matrix.mul_assoc, idem]
  have zero : Wᴴ * W = 0 := by
    rw [expand, idemH, idem, key]
    abel
  have hW0 : W = 0 := Matrix.conjTranspose_mul_self_eq_zero.mp zero
  have selfAdj : Aᴴ = A := by
    have hA' : A = Aᴴ * A := sub_eq_zero.mp hW0
    calc Aᴴ = (Aᴴ * A)ᴴ := by rw [← hA']
      _ = Aᴴ * A := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
      _ = A := hA'.symm
  have unit : A * η = z := by
    rw [hA, frobeniusLeftAction_at_unit m z η 1 laws.rightUnit, Matrix.one_mul]
  change Aᴴ * η = z
  rw [selfAdj, unit]

end SymPlGH.CopyPartition
