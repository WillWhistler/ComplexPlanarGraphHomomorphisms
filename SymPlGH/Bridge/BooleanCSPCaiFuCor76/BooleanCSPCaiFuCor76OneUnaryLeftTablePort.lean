module

public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76OneUnaryPlaneFromRotation

/-!
# Read the repeated-leaf target map at a printed source row port

The row combinatorics is phrased on the explicit expanded source row.
This lemma transports any of its current/next-port witnesses into the
numeric left rotation table of the complete encoded target map.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.CSP

private theorem caiFuPower_nextPort_cast
    {edgeCount : ℕ} {first second : Row edgeCount}
    (heq : first = second)
    (port : Fin second.ports.length) :
    first.nextPort
        (Fin.cast
          (congrArg (fun current => current.ports.length) heq).symm
          port) = second.nextPort port := by
  cases heq
  rfl

/-- Read the canonical target map at any port of a printed expanded
variable row. The formula includes both old and new edges. -/
theorem caiFuCor76OneUnaryTargetMap_left_at_sourcePort
    (code : RawInstance) (base : RawCode)
    (htargetLeft : ∀ edge : Fin
        (caiFuCor76OneUnaryLeafCode code base).edgeCount,
      (sidePorts (caiFuCor76OneUnaryLeafCode code base).left).count
        edge = 1)
    (htargetRight : ∀ edge : Fin
        (caiFuCor76OneUnaryLeafCode code base).edgeCount,
      (sidePorts (caiFuCor76OneUnaryLeafCode code base).right).count
        edge = 1)
    (row : Fin base.left.length)
    (port : Fin
      (caiFuCor76PowerLeafLeftRow base
        (caiFuCor76OneUnaryLeafSites code base)
        (base.left.get row)).ports.length) :
    (markerMapNumericTables
      (caiFuCor76OneUnaryTargetMap code base
        htargetLeft htargetRight)).1[
          2 * ((caiFuCor76PowerLeafLeftRow base
            (caiFuCor76OneUnaryLeafSites code base)
            (base.left.get row)).ports.get port).val]? =
      some (2 * ((caiFuCor76PowerLeafLeftRow base
        (caiFuCor76OneUnaryLeafSites code base)
        (base.left.get row)).nextPort port).val) := by
  let target := caiFuCor76OneUnaryLeafCode code base
  let targetRow : Fin target.left.length :=
    ⟨row.val, by
      change row.val <
        (caiFuCor76OneUnaryLeafCode code base).left.length
      simpa only [caiFuCor76OneUnaryLeafCode_left_length]
        using row.isLt⟩
  have hrow : target.left.get targetRow =
      caiFuCor76PowerLeafLeftRow base
        (caiFuCor76OneUnaryLeafSites code base)
        (base.left.get row) := by
    simp [target, targetRow,
      caiFuCor76OneUnaryLeafCode]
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
        (caiFuCor76OneUnaryLeafSites code base)
        (base.left.get row)).ports.get port := by
    simp [target, targetRow, targetPort,
      caiFuCor76OneUnaryLeafCode, Fin.cast,
      List.get_eq_getElem]
  have hnext :
      (target.left.get targetRow).nextPort targetPort =
      (caiFuCor76PowerLeafLeftRow base
        (caiFuCor76OneUnaryLeafSites code base)
        (base.left.get row)).nextPort port :=
    caiFuPower_nextPort_cast hrow port
  rw [hcurrent, hnext] at htable
  exact htable

end SymPlGH.Bridge
