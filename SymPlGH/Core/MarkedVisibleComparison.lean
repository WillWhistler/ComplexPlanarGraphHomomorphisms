module

public import Mathlib.LinearAlgebra.Isomorphisms
public import SymPlGH.Core.ProjectiveFrame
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
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.ToFun
public import Mathlib.Tactic.TypeStar

/-!
# Formal diagrams and evaluated visible spaces

Suppose `D` is the free linear space of labelled open diagrams, `S` is
the span of their interpreted values, and `C` is the space of closing
contexts. An onto evaluation map `ev: D → S` and a linear closure map
`close: S → (C → F)` make the formal and evaluated visible quotients
canonically equivalent. The theorem preserves the marked class of every
individual formal diagram. No inference from a span element to an
actual diagram is made.

The palette-specific syntax, closure-factorisation and costed evaluator
transport are separate obligations.
-/

@[expose] public section

namespace SymPlGH

variable {F : Type*} [Field F]
variable {D S C : Type*}
variable [AddCommGroup D] [Module F D]
variable [AddCommGroup S] [Module F S]
variable [AddCommGroup C] [Module F C]

/-- Closing every formal diagram after interpreting its open value. -/
def formalClosure
    (ev : D →ₗ[F] S) (close : S →ₗ[F] C →ₗ[F] F) :
    D →ₗ[F] C →ₗ[F] F :=
  close.comp ev

/-- The visible quotient of formal diagrams by all closing contexts. -/
abbrev formalVisible
    (ev : D →ₗ[F] S) (close : S →ₗ[F] C →ₗ[F] F) : Type _ :=
  D ⧸ (formalClosure ev close).ker

/-- The visible quotient of the evaluated span by all contexts. -/
abbrev evaluatedVisible
    (close : S →ₗ[F] C →ₗ[F] F) : Type _ :=
  S ⧸ close.ker

/-- Interpret a formal diagram, then take its evaluated visible class. -/
def evaluationToVisible
    (ev : D →ₗ[F] S) (close : S →ₗ[F] C →ₗ[F] F) :
    D →ₗ[F] evaluatedVisible close :=
  (Submodule.mkQ close.ker).comp ev

/-- The closing functional descends to the evaluated visible quotient. -/
def visibleClosure
    (close : S →ₗ[F] C →ₗ[F] F) :
    evaluatedVisible close →ₗ[F] C →ₗ[F] F :=
  close.ker.liftQ close le_rfl

/-- The visible closure of a mark is the closure. -/
@[simp] theorem visibleClosure_mark
    (close : S →ₗ[F] C →ₗ[F] F) (s : S) :
    visibleClosure close (Submodule.Quotient.mk s) = close s := by
  rfl

/-- The kernel of the visible evaluation is that of the formal closure. -/
theorem evaluationToVisible_ker_eq
    (ev : D →ₗ[F] S) (close : S →ₗ[F] C →ₗ[F] F) :
    (evaluationToVisible ev close).ker = (formalClosure ev close).ker := by
  ext x
  simp only [LinearMap.mem_ker, evaluationToVisible,
    formalClosure, LinearMap.comp_apply]
  exact Submodule.Quotient.mk_eq_zero close.ker

/-- The map on visible classes induced by evaluation. -/
def formalVisibleMap
    (ev : D →ₗ[F] S) (close : S →ₗ[F] C →ₗ[F] F) :
    formalVisible ev close →ₗ[F] evaluatedVisible close :=
  ((formalClosure ev close).ker).liftQ (evaluationToVisible ev close)
    (evaluationToVisible_ker_eq ev close).symm.le

/-- The formal visible map sends the class of `x` to the class of its evaluation. -/
@[simp] theorem formalVisibleMap_mark
    (ev : D →ₗ[F] S) (close : S →ₗ[F] C →ₗ[F] F) (x : D) :
    formalVisibleMap ev close (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (ev x) := by
  rfl

/-- The formal visible map is bijective. -/
theorem formalVisibleMap_bijective
    (ev : D →ₗ[F] S) (close : S →ₗ[F] C →ₗ[F] F)
    (hev : Function.Surjective ev) :
    Function.Bijective (formalVisibleMap ev close) := by
  constructor
  · exact LinearMap.ker_eq_bot.mp (by
      unfold formalVisibleMap
      exact Submodule.ker_liftQ_eq_bot' _ _
        (evaluationToVisible_ker_eq ev close).symm)
  · intro q
    induction q using Quotient.inductionOn' with
    | _ s =>
      obtain ⟨x, rfl⟩ := hev s
      exact ⟨Submodule.Quotient.mk x, by
        simpa only [Submodule.Quotient.mk''_eq_mk] using
          formalVisibleMap_mark ev close x⟩

/-- The canonical visible isomorphism from formal diagrams to their
interpreted span. It sends every formal mark to its evaluated mark. -/
noncomputable def formalVisibleEquiv
    (ev : D →ₗ[F] S) (close : S →ₗ[F] C →ₗ[F] F)
    (hev : Function.Surjective ev) :
    formalVisible ev close ≃ₗ[F] evaluatedVisible close :=
  LinearEquiv.ofBijective (formalVisibleMap ev close)
    (formalVisibleMap_bijective ev close hev)

/-- For surjective `ev`, the formal visible equivalence sends the class of `x` to the class of `ev
    x`. -/
@[simp] theorem formalVisibleEquiv_mark
    (ev : D →ₗ[F] S) (close : S →ₗ[F] C →ₗ[F] F)
    (hev : Function.Surjective ev) (x : D) :
    formalVisibleEquiv ev close hev (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (ev x) := by
  exact formalVisibleMap_mark ev close x

/-- If two interpretations agree on the value of every formal diagram
in every closing context, they have the same formal null space. -/
theorem formalRadical_eq_of_closedValues_eq
    (ev₁ : D →ₗ[F] S) (close₁ : S →ₗ[F] C →ₗ[F] F)
    {S₂ : Type*} [AddCommGroup S₂] [Module F S₂]
    (ev₂ : D →ₗ[F] S₂) (close₂ : S₂ →ₗ[F] C →ₗ[F] F)
    (hclosed : ∀ x : D, ∀ context : C,
      close₁ (ev₁ x) context = close₂ (ev₂ x) context) :
    (formalClosure ev₁ close₁).ker = (formalClosure ev₂ close₂).ker := by
  congr 1
  ext x context
  exact hclosed x context

/-- Equal closed values give a canonical equivalence between the two
evaluated visible spaces. The intermediate formal visible quotient keeps
the identity of each labelled open diagram. -/
noncomputable def interpretedVisibleEquiv
    (ev₁ : D →ₗ[F] S) (close₁ : S →ₗ[F] C →ₗ[F] F)
    {S₂ : Type*} [AddCommGroup S₂] [Module F S₂]
    (ev₂ : D →ₗ[F] S₂) (close₂ : S₂ →ₗ[F] C →ₗ[F] F)
    (hev₁ : Function.Surjective ev₁)
    (hev₂ : Function.Surjective ev₂)
    (hclosed : ∀ x : D, ∀ context : C,
      close₁ (ev₁ x) context = close₂ (ev₂ x) context) :
    evaluatedVisible close₁ ≃ₗ[F] evaluatedVisible close₂ :=
  ((formalVisibleEquiv ev₁ close₁ hev₁).symm.trans
    (Submodule.quotEquivOfEq
      (formalClosure ev₁ close₁).ker
      (formalClosure ev₂ close₂).ker
      (formalRadical_eq_of_closedValues_eq ev₁ close₁ ev₂ close₂ hclosed))).trans
    (formalVisibleEquiv ev₂ close₂ hev₂)

/-- If the two evaluations are surjective and give the same closed values in every context, the
    interpreted visible equivalence sends the class of `ev₁ x` to the class of `ev₂ x`. -/
@[simp] theorem interpretedVisibleEquiv_mark
    (ev₁ : D →ₗ[F] S) (close₁ : S →ₗ[F] C →ₗ[F] F)
    {S₂ : Type*} [AddCommGroup S₂] [Module F S₂]
    (ev₂ : D →ₗ[F] S₂) (close₂ : S₂ →ₗ[F] C →ₗ[F] F)
    (hev₁ : Function.Surjective ev₁)
    (hev₂ : Function.Surjective ev₂)
    (hclosed : ∀ x : D, ∀ context : C,
      close₁ (ev₁ x) context = close₂ (ev₂ x) context)
    (x : D) :
    interpretedVisibleEquiv ev₁ close₁ ev₂ close₂ hev₁ hev₂ hclosed
        (Submodule.Quotient.mk (ev₁ x)) =
      Submodule.Quotient.mk (ev₂ x) := by
  have hfirst :
      (formalVisibleEquiv ev₁ close₁ hev₁).symm
          (Submodule.Quotient.mk (ev₁ x)) =
        Submodule.Quotient.mk x := by
    apply (formalVisibleEquiv ev₁ close₁ hev₁).injective
    simpa only [LinearEquiv.apply_symm_apply] using
      (formalVisibleEquiv_mark ev₁ close₁ hev₁ x).symm
  change (formalVisibleEquiv ev₂ close₂ hev₂)
    ((Submodule.quotEquivOfEq
      (formalClosure ev₁ close₁).ker
      (formalClosure ev₂ close₂).ker
      (formalRadical_eq_of_closedValues_eq ev₁ close₁ ev₂ close₂ hclosed))
        ((formalVisibleEquiv ev₁ close₁ hev₁).symm
          (Submodule.Quotient.mk (ev₁ x)))) =
      Submodule.Quotient.mk (ev₂ x)
  rw [hfirst, Submodule.quotEquivOfEq_mk,
    formalVisibleEquiv_mark]

end SymPlGH
