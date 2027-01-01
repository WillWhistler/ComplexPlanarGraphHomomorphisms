module

public import SymPlGH.Source.CurrentWirePortVisits
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Monoid.OrderDual
public import Mathlib.Algebra.Order.Monoid.Unbundled.Pow

/-!
# Current routes from the edges of a macro drawing

An outgoing rail is joined to its original incoming rail by one
of the measured wire pieces. A transport or physical passage
continues a named rail, a vacuum supplies a source, and a
designated owner port ends a route.
-/

@[expose] public section

namespace SymPlGH.Source

/-- A coupon has one entry per actual current rail. Pair the
entries and exits of a coupon by using the same rail label. -/
abbrev CurrentCouponRail {T : Type*} (width : T → ℕ) := Σ t, Fin (width t)

/-- Current routes read from the edges of a macro drawing: the wiring of the coupon rails with the
    vertices and outputs. -/
structure NativeCurrentIncidences {T : Type*} (width : T → ℕ) (V O : Type*) where
  wire : (CurrentCouponRail width ⊕ V) ≃ (CurrentCouponRail width ⊕ O)

namespace NativeCurrentIncidences

variable {T V O : Type*} {width : T → ℕ} (I : NativeCurrentIncidences width V O)

/-- The ports of the incidences: vertices, coupon rails and outputs. -/
abbrev Port (_ : NativeCurrentIncidences width V O) := V ⊕ (CurrentCouponRail width ⊕ O)

/-- The continuation of the original piece at a vacuum's output
or at the specified coupon rail. An owner has no continuation. -/
def next : I.Port → Option I.Port
  | .inl v => some (.inr (I.wire (.inr v)))
  | .inr (.inl rail) => some (.inr (I.wire (.inl rail)))
  | .inr (.inr _) => none

/-- The source belongs to the vacuum's one current output. -/
def start : V ↪ I.Port := ⟨Sum.inl, Sum.inl_injective⟩

/-- Every continued entry has a unique original outgoing port.
The two rails of a transport remain distinguished even when their
coupon positions coincide in the drawing. -/
theorem next_previous {a b c : I.Port}
    (first : I.next a = some c) (second : I.next b = some c) : a = b := by
  have same := first.trans second.symm
  rcases a with a | a <;> rcases b with b | b
  · have joined : I.wire (.inr a) = I.wire (.inr b) :=
      Sum.inr.inj (Option.some.inj same)
    exact congrArg Sum.inl (Sum.inr.inj (I.wire.injective joined))
  · rcases b with b | b
    · exact (Sum.inr_ne_inl (I.wire.injective (Sum.inr.inj (Option.some.inj same)))).elim
    · cases second
  · rcases a with a | a
    · exact (Sum.inl_ne_inr (I.wire.injective (Sum.inr.inj (Option.some.inj same)))).elim
    · cases first
  · rcases a with a | a <;> rcases b with b | b
    · have joined : I.wire (.inl a) = I.wire (.inl b) :=
        Sum.inr.inj (Option.some.inj same)
      exact congrArg (fun r => Sum.inr (Sum.inl r)) (Sum.inl.inj (I.wire.injective joined))
    · cases second
    · cases first
    · cases first

/-- No port precedes a start port. -/
theorem start_has_no_previous (v : V) (p : I.Port) : I.next p ≠ some (I.start v) := by
  intro enters
  rcases p with v' | p
  · exact Sum.inr_ne_inl (Option.some.inj enters)
  · rcases p with h | o
    · exact Sum.inr_ne_inl (Option.some.inj enters)
    · cases enters

/-- A route from a vacuum cannot merge with another such route or
revisit its own port. This uses the joining edges of the macro
drawing and the two distinct rails of any transport. -/
theorem unique_visit {a b : V} {i j : ℕ} {p : I.Port}
    (first : followCurrentWire I.next i (I.start a) = some p)
    (second : followCurrentWire I.next j (I.start b) = some p) :
    a = b ∧ i = j :=
  currentWire_unique_visit I.next I.start I.next_previous I.start_has_no_previous first second

variable [Fintype T] [Fintype V] [Fintype O]

end NativeCurrentIncidences
end SymPlGH.Source
