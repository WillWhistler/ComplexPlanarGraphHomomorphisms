module

public import SymPlGH.Bridge.Compact.CompactAcceptedStateAppendProgram
public import SymPlGH.Statement.FieldFirstNonzeroIndexProgram
public import SymPlGH.Core.ExactPivotSearch
public import SymPlGH.Bridge.CoordinateOrderedPivotFoldCorrect
public import SymPlGH.Core.ExactPivotCompactInsert
/-!
# Exact raw representation of accepted compact basis states

The compact basis stores proof-carrying function-valued rows. This
adapter erases those proofs and prints each accepted row over the
supplied coordinate order, retaining the full genuine-sample label
list in each normalized witness row. On an accepted candidate, the
standard TM2 append program computes exactly the printed state of
the algebraic `extendAt` update. No reconstruction from an arbitrary
raw state or candidate-input producer is claimed here.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement

variable {d : ℕ} (P : Presentation d)
  {I A : Type} [DecidableEq I]

/-- Erase a compact basis to its literal physical accepted-state
fields, keeping normalized witness labels as well as coefficients. -/
def compactAcceptedStateRaw
    (feature : A → I → P.K) (coordinateOrder : List I)
    (state : CompactPivotSampleBasis feature) :
    RawCompactAcceptedState A P.K :=
  (state.basis.samples,
    (coordinateNumericPivotRows P coordinateOrder
      (state.basis.rows.map WitnessedPivotRow.toPivotRow),
      state.basis.rows.map WitnessedPivotRow.coefficients))

/-- Exact physical packet appended by one algebraically certified
successful compact insertion. -/
def compactAcceptedPacketRaw
    [DecidableEq A]
    (feature : A → I → P.K) (coordinateOrder : List I)
    (state : CompactPivotSampleBasis feature) (candidate : A)
    (pivot : I)
    (hpivot :
      (witnessedPivotReduce state.basis.rows
        (feature candidate)).1 pivot ≠ 0) :
    RawCompactAcceptedPacket A P.K :=
  (candidate,
    ((coordinateOrder.idxOf pivot,
        coordinateOrder.map
          (witnessedPivotReduce state.basis.rows
            (feature candidate)).1),
      (normalizedRemainderRow feature state.basis
        state.supported state.nodupSamples
        candidate pivot hpivot).coefficients))

/-- The raw accepted state of the empty basis is `([], ([], []))`. -/
@[simp] theorem compactAcceptedStateRaw_empty
    (feature : A → I → P.K) (coordinateOrder : List I) :
    compactAcceptedStateRaw P feature coordinateOrder
      (CompactPivotSampleBasis.empty feature) =
        ([], ([], [])) := by
  rfl

end SymPlGH.Bridge
