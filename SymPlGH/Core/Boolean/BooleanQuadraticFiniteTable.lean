module

public import Mathlib.Data.ZMod.Basic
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
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Order.Interval.Finset.SuccPred
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.PNat.Basic
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar

/-!
# A physical finite table for Boolean quadratic phases

Each unary row contains an assignment bit and a coefficient modulo four.
Each pair row contains two assignment bits and one bilinear coefficient
modulo two. The row lists are the actual input; they can have varying
lengths. This module defines an executable evaluation of their phase.
It does not silently generate a quadratic number of pair rows from a
more compact representation.
-/

@[expose] public section

namespace SymPlGH.Core

/-- One bit and its phase coefficient modulo four. -/
abbrev BooleanUnaryPhaseRow := Bool × Fin 4

/-- Two bits and their Boolean pair coefficient. -/
abbrev BooleanPairPhaseRow := (Bool × Bool) × Bool

/-- Addition in the four-element phase ring, represented by `Fin 4`. -/
def addPhase4 (left right : Fin 4) : Fin 4 :=
  ⟨(left.val + right.val) % 4, Nat.mod_lt _ (by decide)⟩

/-- A unary row contributes its coefficient exactly when its bit is set. -/
def unaryPhaseContribution (row : BooleanUnaryPhaseRow) : Fin 4 :=
  if row.1 then row.2 else 0

/-- A pair row contributes two modulo four exactly when all three bits
are set. Its fourth-root phase is then `-1`. -/
def pairPhaseContribution (row : BooleanPairPhaseRow) : Fin 4 :=
  if row.1.1 && row.1.2 && row.2 then 2 else 0

/-- Produce the physical list of mod-four phase terms from the rows. -/
def booleanPhaseTerms
    (unary : List BooleanUnaryPhaseRow)
    (pairs : List BooleanPairPhaseRow) : List (Fin 4) :=
  unary.map unaryPhaseContribution ++
    pairs.map pairPhaseContribution

/-- Evaluate a physical list of phase terms by a bounded-state fold. -/
def sumPhase4 (terms : List (Fin 4)) : Fin 4 :=
  terms.foldl (fun total term => addPhase4 total term) 0

/-- The exact phase exponent of a physically supplied Boolean table. -/
def booleanPhaseTable
    (unary : List BooleanUnaryPhaseRow)
    (pairs : List BooleanPairPhaseRow) : Fin 4 :=
  sumPhase4 (booleanPhaseTerms unary pairs)

/-- The unary phase contribution of a row, as an element of `ZMod 4`, is the row's phase if its
    flag is set and `0` otherwise. -/
@[simp] theorem unaryPhaseContribution_cast
    (row : BooleanUnaryPhaseRow) :
    ((unaryPhaseContribution row).val : ZMod 4) =
      if row.1 then (row.2.val : ZMod 4) else 0 := by
  rcases row with ⟨bit, coefficient⟩
  cases bit <;> rfl

/-- The pair phase contribution of a row is `2` when both bits and the flag are set. -/
@[simp] theorem pairPhaseContribution_cast
    (row : BooleanPairPhaseRow) :
    ((pairPhaseContribution row).val : ZMod 4) =
      if row.1.1 && row.1.2 && row.2 then (2 : ZMod 4) else 0 := by
  rcases row with ⟨⟨first, second⟩, pairing⟩
  cases first <;> cases second <;> cases pairing <;> rfl

/-- There is one phase term per unary and per pair row. -/
@[simp] theorem phaseTerms_length
    (unary : List BooleanUnaryPhaseRow)
    (pairs : List BooleanPairPhaseRow) :
    (booleanPhaseTerms unary pairs).length =
      unary.length + pairs.length := by
  simp [booleanPhaseTerms]

/-- Phase addition is addition in `ZMod 4`. -/
@[simp] theorem addPhase4_cast
    (left right : Fin 4) :
    ((addPhase4 left right).val : ZMod 4) =
      (left.val : ZMod 4) + (right.val : ZMod 4) := by
  simp [addPhase4]

/-- The phase sum is the sum in `ZMod 4`. -/
theorem sumPhase4_cast (terms : List (Fin 4)) :
    ((sumPhase4 terms).val : ZMod 4) =
      (terms.map fun term => (term.val : ZMod 4)).sum := by
  suffices ∀ initial : Fin 4,
      ((terms.foldl (fun total term => addPhase4 total term) initial).val : ZMod 4) =
        (initial.val : ZMod 4) +
          (terms.map fun term => (term.val : ZMod 4)).sum by
    simpa [sumPhase4] using this 0
  induction terms with
  | nil => simp
  | cons term terms ih =>
      intro initial
      simpa only [List.foldl_cons, List.map_cons, List.sum_cons,
        addPhase4_cast, add_assoc] using ih (addPhase4 initial term)

/-- The executable exponent equals the expected mod-four polynomial in
the supplied table entries. -/
theorem booleanPhaseTable_cast
    (unary : List BooleanUnaryPhaseRow)
    (pairs : List BooleanPairPhaseRow) :
    ((booleanPhaseTable unary pairs).val : ZMod 4) =
      (unary.map fun row =>
        if row.1 then (row.2.val : ZMod 4) else 0).sum +
      (pairs.map fun row =>
        if row.1.1 && row.1.2 && row.2 then (2 : ZMod 4) else 0).sum := by
  rw [booleanPhaseTable, sumPhase4_cast]
  simp [booleanPhaseTerms, List.map_append, List.sum_append,
    List.map_map, Function.comp_def]

end SymPlGH.Core
