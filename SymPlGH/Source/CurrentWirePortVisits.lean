module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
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
public import Batteries.Tactic.SeqFocus
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Set.Piecewise
public import Mathlib.Logic.Embedding.Set
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# Count all current retractions by original directed ports

The transition follows the old current through the named rail at
each transport. A vacuum's entry port has no predecessor. A common
coupon may be visited at several of its ports.
-/

@[expose] public section

namespace SymPlGH.Source

/-- The actual directed port reached after the stated number
of old transport or passage transitions. -/
def followCurrentWire {P : Type*} (next : P → Option P) : ℕ → P → Option P
  | 0, p => some p
  | n + 1, p => (followCurrentWire next n p).bind next

variable {P V : Type*} (next : P → Option P) (start : V ↪ P)

/-- Fixed continuations with unique predecessors make visits
distinct across both time and vacuum. This also rules out revisiting
the same directed port along one route. -/
theorem currentWire_unique_visit
    (previous : ∀ {a b c : P}, next a = some c → next b = some c → a = b)
    (vacuum : ∀ (v : V) (p : P), next p ≠ some (start v))
    {a b : V} {i j : ℕ} {p : P}
    (first : followCurrentWire next i (start a) = some p)
    (second : followCurrentWire next j (start b) = some p) :
    a = b ∧ i = j := by
  induction i generalizing j p with
  | zero =>
    have atStart : start a = p := Option.some.inj first
    subst p
    cases j with
    | zero => exact ⟨start.injective (Option.some.inj second).symm,rfl⟩
    | succ j =>
      cases h : followCurrentWire next j (start b) with
      | none => simp [followCurrentWire,h] at second
      | some q => exact (vacuum a q (by simpa only [followCurrentWire,h,Option.bind_some] using second)).elim
  | succ i ih =>
    cases h : followCurrentWire next i (start a) with
    | none => simp [followCurrentWire,h] at first
    | some q =>
      have move : next q = some p := by simpa only [followCurrentWire,h,Option.bind_some] using first
      cases j with
      | zero =>
        have atStart : start b = p := Option.some.inj second
        exact (vacuum b q (atStart.symm ▸ move)).elim
      | succ j =>
        cases h' : followCurrentWire next j (start b) with
        | none => simp [followCurrentWire,h'] at second
        | some q' =>
          have move' : next q' = some p := by simpa only [followCurrentWire,h',Option.bind_some] using second
          have same := previous move move'
          have earlier := ih h (same.symm ▸ h')
          exact ⟨earlier.1,congrArg Nat.succ earlier.2⟩

end SymPlGH.Source
