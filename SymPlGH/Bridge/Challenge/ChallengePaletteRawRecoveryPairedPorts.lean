module

public import SymPlGH.Bridge.Challenge.ChallengePaletteRawRecoveryRows
public import SymPlGH.Diagram.ClosedBipartiteRightRankOfPairing

/-!
# Recovered edge names of physically paired ports

The recovered statement rows reverse each physical port order. A
right physical flag paired with a left physical flag therefore gives
the same numeric edge at the two reversed recovered row ports.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram

/-- The recovered right rows pair each port with the matching left port. -/
theorem recoverTrueFalseRows_pairedPorts_get
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (hclosed : code.shape.boundaryCount = 0)
    (hbipartite : BipartiteEdges code)
    (right : {vertex : Fin code.shape.vertexCount //
      labelledVertexSide code vertex = true})
    (left : {vertex : Fin code.shape.vertexCount //
      labelledVertexSide code vertex = false})
    (rightPort : Fin (code.shape.arity right.1))
    (leftPort : Fin (code.shape.arity left.1))
    (hpair : code.shape.pairing
        (code.shape.portFlag right.1 rightPort) =
      code.shape.portFlag left.1 leftPort) :
    (recoverTrueRow code hwell hclosed hbipartite right).ports.get
      (Fin.cast (recoverTrueRow_ports_length code hwell hclosed
        hbipartite right).symm (Fin.rev rightPort)) =
    (recoverFalseRow code left).ports.get
      (Fin.cast (recoverFalseRow_ports_length code left).symm
        (Fin.rev leftPort)) := by
  rw [recoverTrueRow_ports_get, recoverFalseRow_ports_get]
  have hnumber := code.shape.rightEdgeNumbering_of_pairing
    hwell (labelledVertexSide code) hclosed hbipartite
    ⟨right, rightPort⟩ ⟨left, leftPort⟩ hpair
  simpa using hnumber

/-- The same pairing equality at the actual recovered `RawCode` row
addresses, using zero-based row indices and the reversed physical
port positions. -/
theorem recoverClosedRawCode_pairedPorts_getElem
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (hclosed : code.shape.boundaryCount = 0)
    (hbipartite : BipartiteEdges code)
    (right : {vertex : Fin code.shape.vertexCount //
      labelledVertexSide code vertex = true})
    (left : {vertex : Fin code.shape.vertexCount //
      labelledVertexSide code vertex = false})
    (rightPort : Fin (code.shape.arity right.1))
    (leftPort : Fin (code.shape.arity left.1))
    (hpair : code.shape.pairing
        (code.shape.portFlag right.1 rightPort) =
      code.shape.portFlag left.1 leftPort) :
    let raw := recoverClosedRawCode code hwell hclosed hbipartite
    let rightIndex := Fin.cast
      (recoverClosedRawCode_rowCounts code hwell hclosed hbipartite).2.symm
      ((labelledSideVertexEquiv code true) right)
    let leftIndex := Fin.cast
      (recoverClosedRawCode_rowCounts code hwell hclosed hbipartite).1.symm
      ((labelledSideVertexEquiv code false) left)
    (raw.right.get rightIndex).ports[(Fin.rev rightPort).val]? =
      (raw.left.get leftIndex).ports[(Fin.rev leftPort).val]? := by
  let rightIndex := (labelledSideVertexEquiv code true) right
  let leftIndex := (labelledSideVertexEquiv code false) left
  have hrightRow := recoverClosedRawCode_right_get code hwell hclosed
    hbipartite rightIndex
  have hleftRow := recoverClosedRawCode_left_get code hwell hclosed
    hbipartite leftIndex
  have hrightPort := congrArg
    (fun row => row.ports[(Fin.rev rightPort).val]?) hrightRow
  have hleftPort := congrArg
    (fun row => row.ports[(Fin.rev leftPort).val]?) hleftRow
  dsimp only [rightIndex, leftIndex] at hrightPort hleftPort
  simp only [Equiv.symm_apply_apply] at hrightPort hleftPort
  have hr : (Fin.rev rightPort).val <
      (recoverTrueRow code hwell hclosed hbipartite right).ports.length := by
    rw [recoverTrueRow_ports_length]
    exact (Fin.rev rightPort).isLt
  have hl : (Fin.rev leftPort).val <
      (recoverFalseRow code left).ports.length := by
    rw [recoverFalseRow_ports_length]
    exact (Fin.rev leftPort).isLt
  have hmiddle :
      (recoverTrueRow code hwell hclosed hbipartite right).ports[
        (Fin.rev rightPort).val]? =
      (recoverFalseRow code left).ports[(Fin.rev leftPort).val]? := by
    rw [List.getElem?_eq_getElem hr, List.getElem?_eq_getElem hl]
    have hp := recoverTrueFalseRows_pairedPorts_get code hwell hclosed
      hbipartite right left rightPort leftPort hpair
    simpa [List.get_eq_getElem, Fin.cast] using congrArg some hp
  exact hrightPort.trans (hmiddle.trans hleftPort.symm)

/-- Typed recovered row/port witnesses for a physically paired flag.
The numeric port positions are the reversed physical positions, so
the result feeds a CSP scope lookup without losing port order. -/
theorem recoverClosedRawCode_pairedPorts
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (hclosed : code.shape.boundaryCount = 0)
    (hbipartite : BipartiteEdges code)
    (right : {vertex : Fin code.shape.vertexCount //
      labelledVertexSide code vertex = true})
    (left : {vertex : Fin code.shape.vertexCount //
      labelledVertexSide code vertex = false})
    (rightPort : Fin (code.shape.arity right.1))
    (leftPort : Fin (code.shape.arity left.1))
    (hpair : code.shape.pairing
        (code.shape.portFlag right.1 rightPort) =
      code.shape.portFlag left.1 leftPort) :
    let raw := recoverClosedRawCode code hwell hclosed hbipartite
    let rightIndex := Fin.cast
      (recoverClosedRawCode_rowCounts code hwell hclosed hbipartite).2.symm
      ((labelledSideVertexEquiv code true) right)
    let leftIndex := Fin.cast
      (recoverClosedRawCode_rowCounts code hwell hclosed hbipartite).1.symm
      ((labelledSideVertexEquiv code false) left)
    ∃ recoveredRightPort : Fin (raw.right.get rightIndex).ports.length,
      ∃ recoveredLeftPort : Fin (raw.left.get leftIndex).ports.length,
        recoveredRightPort.val = (Fin.rev rightPort).val ∧
        recoveredLeftPort.val = (Fin.rev leftPort).val ∧
        (raw.right.get rightIndex).ports.get recoveredRightPort =
          (raw.left.get leftIndex).ports.get recoveredLeftPort := by
  dsimp only
  let rightIndex := Fin.cast
    (recoverClosedRawCode_rowCounts code hwell hclosed hbipartite).2.symm
    ((labelledSideVertexEquiv code true) right)
  let leftIndex := Fin.cast
    (recoverClosedRawCode_rowCounts code hwell hclosed hbipartite).1.symm
    ((labelledSideVertexEquiv code false) left)
  have hr : (Fin.rev rightPort).val <
      ((recoverClosedRawCode code hwell hclosed hbipartite).right.get
        rightIndex).ports.length := by
    have hlen :
        ((recoverClosedRawCode code hwell hclosed hbipartite).right.get
          rightIndex).ports.length = code.shape.arity right.1 := by
      simp [rightIndex, recoverClosedRawCode, recoverTrueRow, Fin.cast]
    rw [hlen]
    exact (Fin.rev rightPort).isLt
  have hl : (Fin.rev leftPort).val <
      ((recoverClosedRawCode code hwell hclosed hbipartite).left.get
        leftIndex).ports.length := by
    have hlen :
        ((recoverClosedRawCode code hwell hclosed hbipartite).left.get
          leftIndex).ports.length = code.shape.arity left.1 := by
      simp [leftIndex, recoverClosedRawCode, recoverFalseRow, Fin.cast]
    rw [hlen]
    exact (Fin.rev leftPort).isLt
  let recoveredRightPort : Fin
      ((recoverClosedRawCode code hwell hclosed hbipartite).right.get
        rightIndex).ports.length := ⟨(Fin.rev rightPort).val, hr⟩
  let recoveredLeftPort : Fin
      ((recoverClosedRawCode code hwell hclosed hbipartite).left.get
        leftIndex).ports.length := ⟨(Fin.rev leftPort).val, hl⟩
  refine ⟨recoveredRightPort, recoveredLeftPort, rfl, rfl, ?_⟩
  have hraw := recoverClosedRawCode_pairedPorts_getElem code hwell
    hclosed hbipartite right left rightPort leftPort hpair
  change ((recoverClosedRawCode code hwell hclosed hbipartite).right.get
      rightIndex).ports[(Fin.rev rightPort).val]? =
    ((recoverClosedRawCode code hwell hclosed hbipartite).left.get
      leftIndex).ports[(Fin.rev leftPort).val]? at hraw
  rw [List.getElem?_eq_getElem hr, List.getElem?_eq_getElem hl] at hraw
  exact Option.some.inj hraw

end SymPlGH.Bridge
