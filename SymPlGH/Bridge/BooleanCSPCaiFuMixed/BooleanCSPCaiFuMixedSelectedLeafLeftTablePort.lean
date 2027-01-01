module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedSelectedLeafRightRotation
public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76OneUnaryLeftRowCombinatorics
public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76OneUnaryOccurrenceDecomposition

/-!
# Read a selected-leaf variable-row port in the canonical map

The expanded left row is the same generic power-leaf row used for
fourth-root unary copies. This lemma turns its current and next port
into an exact even-dart rotation entry.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.CSP

private theorem caiFuSelected_nextPort_cast
    {edgeCount : ℕ} {first second : Row edgeCount}
    (heq : first = second)
    (port : Fin second.ports.length) :
    first.nextPort
        (Fin.cast
          (congrArg (fun current => current.ports.length) heq).symm
          port) = second.nextPort port := by
  cases heq
  rfl

/-- Exact even-dart readout at any printed selected-leaf left port. -/
theorem caiFuMixedSelectedLeafTargetMap_left_at_sourcePort
    (code : RawInstance) (base : RawCode) (exceptionalLabel : ℕ)
    (htargetLeft : ∀ edge : Fin
        (caiFuMixedSelectedLeafCode code base exceptionalLabel).edgeCount,
      (sidePorts (caiFuMixedSelectedLeafCode code base
        exceptionalLabel).left).count edge = 1)
    (htargetRight : ∀ edge : Fin
        (caiFuMixedSelectedLeafCode code base exceptionalLabel).edgeCount,
      (sidePorts (caiFuMixedSelectedLeafCode code base
        exceptionalLabel).right).count edge = 1)
    (row : Fin base.left.length)
    (port : Fin
      (caiFuCor76PowerLeafLeftRow base
        (caiFuMixedSelectedLeafSites code base exceptionalLabel)
        (base.left.get row)).ports.length) :
    (markerMapNumericTables
      (caiFuMixedSelectedLeafTargetMap code base exceptionalLabel
        htargetLeft htargetRight)).1[
          2 * ((caiFuCor76PowerLeafLeftRow base
            (caiFuMixedSelectedLeafSites code base exceptionalLabel)
            (base.left.get row)).ports.get port).val]? =
      some (2 * ((caiFuCor76PowerLeafLeftRow base
        (caiFuMixedSelectedLeafSites code base exceptionalLabel)
        (base.left.get row)).nextPort port).val) := by
  let target := caiFuMixedSelectedLeafCode code base exceptionalLabel
  let targetRow : Fin target.left.length :=
    ⟨row.val, by
      change row.val <
        (caiFuMixedSelectedLeafCode code base exceptionalLabel).left.length
      simpa only [caiFuMixedSelectedLeafCode_left_length]
        using row.isLt⟩
  have hrow : target.left.get targetRow =
      caiFuCor76PowerLeafLeftRow base
        (caiFuMixedSelectedLeafSites code base exceptionalLabel)
        (base.left.get row) := by
    simp [target, targetRow, caiFuMixedSelectedLeafCode]
  let targetPort : Fin (target.left.get targetRow).ports.length :=
    Fin.cast
      (congrArg (fun current => current.ports.length) hrow).symm
      port
  have htable := markerMapNumericTables_toMapCode_left_port
    target (canonicalRotation target htargetLeft htargetRight)
    (canonicalRotation_matches target htargetLeft htargetRight)
    targetRow targetPort
  have hcurrent :
      (target.left.get targetRow).ports.get targetPort =
      (caiFuCor76PowerLeafLeftRow base
        (caiFuMixedSelectedLeafSites code base exceptionalLabel)
        (base.left.get row)).ports.get port := by
    simp [target, targetRow, targetPort,
      caiFuMixedSelectedLeafCode, Fin.cast,
      List.get_eq_getElem]
  have hnext :
      (target.left.get targetRow).nextPort targetPort =
      (caiFuCor76PowerLeafLeftRow base
        (caiFuMixedSelectedLeafSites code base exceptionalLabel)
        (base.left.get row)).nextPort port :=
    caiFuSelected_nextPort_cast hrow port
  rw [hcurrent, hnext] at htable
  exact htable

end SymPlGH.Bridge
