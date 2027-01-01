module

public import SymPlGH.Problem.ClassDecoderEnvelope
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel

/-!
# Separation from the Gram matrices of actual decoders

The inputs may be arbitrary placed decoder charts. Their Grams
supply the exact support and diagonal, so no rank-one choice of
row phases is needed to test separation.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Envelope

open scoped Matrix Kronecker

section Gram

variable {I C K : Type*} {X A : I → Type*}
  [Fintype I] [DecidableEq I] [DecidableEq C] [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (A i)] [Field K] [StarRing K]

end Gram

section Chart

variable {I C K : Type*} {X Y Z : I → Type*} [Fintype I] [CommSemiring K]

/-- On each dependent tuple use the exact input chart of that factor. -/
def productDecoderChart (J : ∀ i, Matrix (X i) (Y i) K) :
    Matrix (∀ i, X i) (∀ i, Y i) K :=
  fun x y => ∏ i, J i (x i) (y i)

end Chart
end SymPlGH.Envelope
