/-
Adapted from `planar-homomorphisms-lean/PlanarHom/FinitePermutationCycleCount.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.SetTheory.Cardinal.Finite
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
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.Module.End
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Interval.Finset.SuccPred
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar

/-! Literal finite permutation cycle count, including fixed points.
The empty carrier has zero cycles; no virtual outer face is included here. -/

@[expose] public section

noncomputable section
namespace PlanarHom.FinitePermutationCycles

variable {A B : Type*}

def count (P : Equiv.Perm A) : ℕ := Nat.card (Quotient (Equiv.Perm.SameCycle.setoid P))

theorem count_congr (P : Equiv.Perm A) (Q : Equiv.Perm B) (e : A≃B)
    (he : ∀a b,P.SameCycle a b ↔ Q.SameCycle (e a) (e b)) : count P=count Q := by
  exact Nat.card_congr (Quotient.congr e he)

@[simp] theorem count_empty [IsEmpty A] (P : Equiv.Perm A) : count P=0 := by
  simp [count]

@[simp] theorem count_one (A : Type*) : count (1 : Equiv.Perm A)=Nat.card A := by
  let e : Quotient (Equiv.Perm.SameCycle.setoid (1 : Equiv.Perm A))≃A :=
    { toFun := Quotient.lift (fun a=>a) (fun a b h=>Equiv.Perm.sameCycle_one.mp h)
      invFun := fun a=>Quotient.mk _ a
      left_inv := by intro a; refine Quotient.inductionOn a ?_; intro a; rfl
      right_inv := fun _=>rfl }
  exact Nat.card_congr e

end PlanarHom.FinitePermutationCycles
