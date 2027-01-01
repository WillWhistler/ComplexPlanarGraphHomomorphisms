module

public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagRawCheckedCupDispatchProgram
public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkClosedShapeCupSolver
/-!
# Exact native answer of the checked raw cup dispatcher

The common physical validity predicate includes the closed-shape and
row checks. A positive label alphabet also has the literal loop
agreement check. The answer below uses native tuple weights in each
of the two decodable cases. An empty label alphabet with a
positive-arity vertex has no unit-mass point.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core SymPlGH.Diagram
open scoped Classical BigOperators

variable {input : FiniteNetworkFlagRawInput}

/-- A present answer is a pooled native cup point whose positive
tuple support equals the union of positive supports of all native
points in the same decoded table. -/
def FiniteNetworkFlagRawNativeMaximalAnswer
    (input : FiniteNetworkFlagRawInput)
    (witness : List ℚ) : Prop :=
  (∃ V : FiniteNetworkFlagRawValid input,
    ∃ weights : Fin input.2.2.length → ℚ,
      witness = List.ofFn (V.tupleTable.basicLP.pool weights) ∧
      V.tupleTable.cornerIncidence.NativeRawCupFeasible
        V.tupleTable.basicLP weights ∧
      ∀ chosen : Fin input.2.2.length,
        (0 < weights chosen ↔
          ∃ other : Fin input.2.2.length → ℚ,
            V.tupleTable.cornerIncidence.NativeRawCupFeasible
              V.tupleTable.basicLP other ∧ 0 < other chosen)) ∨
  (∃ Z : FiniteNetworkFlagZeroLabelNullary input,
    ∃ weights : Fin input.2.2.length → ℚ,
      witness = List.ofFn (Z.tupleTable.basicLP.pool weights) ∧
      Z.tupleTable.cornerIncidence.NativeRawCupFeasible
        Z.tupleTable.basicLP weights ∧
      ∀ chosen : Fin input.2.2.length,
        (0 < weights chosen ↔
          ∃ other : Fin input.2.2.length → ℚ,
            Z.tupleTable.cornerIncidence.NativeRawCupFeasible
              Z.tupleTable.basicLP other ∧ 0 < other chosen))

end SymPlGH.Bridge
