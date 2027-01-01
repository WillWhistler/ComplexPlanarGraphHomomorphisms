module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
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
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.ToFun
public import Mathlib.Tactic.TypeStar

/-!
# Implementers of the isomorphisms of the blocks on their matrix units

See Lemma 17.27.

An isomorphism of the neutral algebras permuting their blocks is given on the matrix units by a block map and, at every
block, an implementing matrix with a two-sided inverse (`UnitImpl`): the unit `(i, p, q)` goes to
`W i * E (blk i) p q * (W i)⁻¹`, written in the units of the image block (`UnitImpl.conj`). Applied to the units of a
letter at every pair of labels it is a family of the same type (`unitConjF`). The trivial implementer gives the units
themselves (`UnitImpl.conj_refl`, `unitConjF_refl`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open scoped BigOperators

/-- **An implementer of an isomorphism of the blocks on their matrix units** (Lemma 17.27): a block map and, at
every block, an implementing matrix with a two-sided inverse. -/
structure UnitImpl (Blk : Type) (B : ℕ) where
  blk : Blk ≃ Blk
  W : Blk → Matrix (Fin B) (Fin B) ℂ
  Wi : Blk → Matrix (Fin B) (Fin B) ℂ
  mul_inv : ∀ i, W i * Wi i = 1
  inv_mul : ∀ i, Wi i * W i = 1

namespace UnitImpl

variable {Blk : Type} {B : ℕ}

/-- The trivial implementer: the identity block map and identity matrices. -/
def refl (Blk : Type) (B : ℕ) : UnitImpl Blk B :=
  ⟨Equiv.refl Blk, fun _ => 1, fun _ => 1, fun _ => mul_one 1, fun _ => mul_one 1⟩

/-- **The image of a unit under an implementer**: `W i * E (blk i) p q * (W i)⁻¹` in the units `f` of the image
block. -/
def conj (I : UnitImpl Blk B) {M : Type} [AddCommMonoid M] [Module ℂ M] (f : Blk → Fin B → Fin B → M)
    (i : Blk) (p q : Fin B) : M :=
  ∑ r, ∑ s, (I.W i r p * I.Wi i q s) • f (I.blk i) r s

/-- **The trivial implementer gives the units themselves.** -/
theorem conj_refl {M : Type} [AddCommMonoid M] [Module ℂ M] (f : Blk → Fin B → Fin B → M) (i : Blk)
    (p q : Fin B) : (refl Blk B).conj f i p q = f i p q := by
  classical
  unfold conj refl
  simp only [Equiv.refl_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single p (fun r _ hr => by simp [hr]) (by simp)]
  rw [Finset.sum_eq_single q (fun s _ hs => by simp [Ne.symm hs]) (by simp)]
  simp

end UnitImpl

/-- **The units of a letter under an implementer** at every pair of labels: a family of the type of the units. -/
def unitConjF {L J₀ Blk : Type} {B : ℕ} {Idx : L → J₀ → J₀ → Type} [∀ y a b, Fintype (Idx y a b)]
    (I : UnitImpl Blk B) (mF : ∀ y : L, Blk → Fin B → Fin B → ∀ a b : J₀, Matrix (Idx y a b) (Idx y a b) ℂ) :
    ∀ y : L, Blk → Fin B → Fin B → ∀ a b : J₀, Matrix (Idx y a b) (Idx y a b) ℂ :=
  fun y i p q a b => I.conj (fun i' r s => mF y i' r s a b) i p q

/-- **Under the trivial implementer the units of a letter are the units.** -/
theorem unitConjF_refl {L J₀ Blk : Type} {B : ℕ} {Idx : L → J₀ → J₀ → Type} [∀ y a b, Fintype (Idx y a b)]
    (mF : ∀ y : L, Blk → Fin B → Fin B → ∀ a b : J₀, Matrix (Idx y a b) (Idx y a b) ℂ) :
    unitConjF (UnitImpl.refl Blk B) mF = mF := by
  funext y i p q a b
  exact UnitImpl.conj_refl _ i p q

end SymPlGH.Evaluation.Ordinary.TypedRecord
