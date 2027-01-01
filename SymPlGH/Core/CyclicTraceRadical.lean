module

public import Mathlib.RingTheory.TwoSidedIdeal.Lattice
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
public import Mathlib.Algebra.Group.Action.FunLike
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Data.Int.CharZero
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Nat.Cast.Order.Basic
public import Mathlib.Order.CompleteLattice.Finset
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar

/-!
# The radical of a cyclic trace

The annihilator of the pairing `(x, y) ↦ trace (x * y)` is a two-sided
ideal in any associative ring equipped with an additive cyclic trace.
This is the algebraic part of the negligible-operator construction; it
does not assume a classification of the resulting quotient.
-/

@[expose] public section

namespace SymPlGH

universe u v

/-- An additive trace on a ring that is invariant under cyclic exchange
of two factors. -/
structure CyclicTrace (A : Type u) (K : Type v) [Ring A] [AddCommGroup K] where
  /-- The additive trace functional. -/
  toAddMonoidHom : A →+ K
  /-- Cyclicity for products of two factors. -/
  map_mul_comm : ∀ x y : A, toAddMonoidHom (x * y) = toAddMonoidHom (y * x)

namespace CyclicTrace

variable {A : Type u} {K : Type v} [Ring A] [AddCommGroup K]

/-- An element is negligible when its trace pairing with every element
of the same ring vanishes. -/
def radical (τ : CyclicTrace A K) : TwoSidedIdeal A :=
  TwoSidedIdeal.mk'
    {x | ∀ y : A, τ.toAddMonoidHom (x * y) = 0}
    (by simp)
    (by
      intro x y hx hy z
      simpa [add_mul] using congrArg₂ (· + ·) (hx z) (hy z))
    (by
      intro x hx y
      simpa using congrArg Neg.neg (hx y))
    (by
      intro x y hy z
      calc
        τ.toAddMonoidHom ((x * y) * z) =
            τ.toAddMonoidHom (y * (z * x)) := by
              rw [mul_assoc, τ.map_mul_comm x (y * z), mul_assoc]
        _ = 0 := hy (z * x))
    (by
      intro x y hx z
      simpa only [mul_assoc] using hx (y * z))

/-- An element lies in the radical of a cyclic trace when it pairs to zero with everything. -/
@[simp]
theorem mem_radical_iff (τ : CyclicTrace A K) (x : A) :
    x ∈ τ.radical ↔ ∀ y : A, τ.toAddMonoidHom (x * y) = 0 :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _

/-- The trace itself vanishes on its radical, by testing against the unit. -/
theorem map_eq_zero_of_mem_radical (τ : CyclicTrace A K) {x : A}
    (hx : x ∈ τ.radical) : τ.toAddMonoidHom x = 0 := by
  simpa using (τ.mem_radical_iff x).mp hx 1

/-- The quotient by the trace radical, as a ring congruence quotient. -/
abbrev VisibleQuotient (τ : CyclicTrace A K) : Type u :=
  τ.radical.ringCon.Quotient

/-- The trace descends to the visible quotient. -/
def quotientTrace (τ : CyclicTrace A K) :
    CyclicTrace τ.VisibleQuotient K where
  toAddMonoidHom :=
    { toFun := fun q => Quotient.liftOn' q τ.toAddMonoidHom
        (by
          intro x y hxy
          have hmem : x - y ∈ τ.radical :=
            (τ.radical.rel_iff x y).mp hxy
          have hzero := τ.map_eq_zero_of_mem_radical hmem
          exact sub_eq_zero.mp (by simpa using hzero))
      map_zero' := by
        change τ.toAddMonoidHom 0 = 0
        exact map_zero τ.toAddMonoidHom
      map_add' := by
        intro x y
        induction x using Quotient.inductionOn' with
        | _ x =>
          induction y using Quotient.inductionOn' with
          | _ y => exact τ.toAddMonoidHom.map_add x y }
  map_mul_comm := by
    intro x y
    induction x using Quotient.inductionOn' with
    | _ x =>
      induction y using Quotient.inductionOn' with
      | _ y => exact τ.map_mul_comm x y

/-- The trace on the visible quotient agrees with the trace. -/
@[simp]
theorem quotientTrace_coe (τ : CyclicTrace A K) (x : A) :
    τ.quotientTrace.toAddMonoidHom (x : τ.VisibleQuotient) =
      τ.toAddMonoidHom x := rfl

end CyclicTrace

end SymPlGH
