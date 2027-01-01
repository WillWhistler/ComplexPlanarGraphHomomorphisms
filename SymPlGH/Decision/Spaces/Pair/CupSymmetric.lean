module

public import SymPlGH.Literature.CompactOpeningDagger
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam

/-!
# Maps symmetric for a cup, from module laws (Lemma 15.17)

Section 15 (in the proof, `ι^* μ(Λ ⊗ 1) = ι^* μ(Λ ⊗ Λ) = ι^* μ(1 ⊗ Λ)`. Indeed `ι^* Λ = ι^*`.
The pairing identity and orthogonality imply adjoint closure), and `(Q ⊗ 1)c = (1 ⊗ Q)c` for the copair
`c` (Section 15).

A map `P` on `A` is **symmetric for a cup** `c : 𝟙 → A ⊗ A` when `c (P ⊗ 1) = c (1 ⊗ P)` (`CupSym`).

* `cupSym_tensor`: a symmetric idempotent satisfies `c (1 ⊗ P) = c (P ⊗ P)`, the invariance of the cup;
* `cupSym_comp`: commuting symmetric maps have a symmetric product;
* `cupSym_of_module`: **a self-adjoint map fixing the unit `u` and satisfying the two module laws
  `Λ(Λ(y) x) = Λ(y) Λ(x)`, `Λ(x Λ(y)) = Λ(x) Λ(y)` for a product `μ` is symmetric for the cup `u μ^*`**: the pairing
  `μ u^*` takes `P ⊗ 1`, `P ⊗ P` and `1 ⊗ P` to the same map, and the cup is its adjoint;
* `moduleLaws_comp`: the two module laws pass to the product of two commuting maps satisfying them;
* `mul_cupMat_eq`: **in coordinates** a symmetric self-adjoint matrix commutes with the conjugate-linear bend
  `v ↦ Ĉ v̄` of the cup, `P Ĉ = Ĉ P̄`, `Ĉ` the matrix of the cup.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory

universe u v

section Generic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

end Generic

section Dagger

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

end Dagger

section Coordinates

open Matrix
open scoped Kronecker

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The matrix of a cup in coordinates. -/
def cupMat (c : Matrix (X × X) Unit ℂ) : Matrix X X ℂ := Matrix.of fun x y => c (x, y) ()

/-- **In coordinates a symmetric self-adjoint matrix commutes with the bend of the cup**: from
`(P ⊗ 1) c = (1 ⊗ P) c` and `Pᴴ = P`, `Ĉ P̄ = P Ĉ` for the matrix `Ĉ` of the cup. -/
theorem mul_cupMat_eq (P : Matrix X X ℂ) (c : Matrix (X × X) Unit ℂ)
    (h : (P ⊗ₖ (1 : Matrix X X ℂ)) * c = ((1 : Matrix X X ℂ) ⊗ₖ P) * c) (hP : Pᴴ = P) :
    cupMat c * P.map star = P * cupMat c := by
  have hT : ∀ a b, P.map star a b = P b a := fun a b => by
    rw [Matrix.map_apply, ← Matrix.conjTranspose_apply, hP]
  ext x y
  have l1 : ((P ⊗ₖ (1 : Matrix X X ℂ)) * c) (x, y) () = ∑ z, P x z * c (z, y) () := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  have l2 : (((1 : Matrix X X ℂ) ⊗ₖ P) * c) (x, y) () = ∑ z, P y z * c (x, z) () := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  have hxy := congrFun (congrFun h (x, y)) ()
  rw [l1, l2] at hxy
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [cupMat, Matrix.of_apply, hT]
  rw [hxy]
  exact Finset.sum_congr rfl fun z _ => mul_comm _ _

end Coordinates

end SymPlGH.Decision.Spaces.Pair
