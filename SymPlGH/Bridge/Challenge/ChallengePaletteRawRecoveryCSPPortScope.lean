module

public import SymPlGH.Bridge.Challenge.ChallengePaletteRawRecoveryPairedPorts
public import SymPlGH.Bridge.RawCodePairedPortTransport

/-!
# Physical pairing readout through the planar CSP printer

This combines the complete geometry transport: a physical right port
paired to a physical left port has the left row as its extracted CSP
scope value after recovery, copied-circle padding, row reordering and
right-major edge renaming. The local port index is reversed exactly
once by recovery and is then kept fixed.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram

/-- After padding with isolated left rows, permuting rows and renaming edges, a recovered
    right-left pair corresponds to rows of the final code whose scope records the pairing. -/
theorem recoveredPair_scopeAfterPaddingRenumbering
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
      code.shape.portFlag left.1 leftPort)
    (count : ℕ)
    (leftPerm : Equiv.Perm (Fin
      (appendIsolatedLeftRows
        (recoverClosedRawCode code hwell hclosed hbipartite)
        count).left.length))
    (rightPerm : Equiv.Perm (Fin
      (appendIsolatedLeftRows
        (recoverClosedRawCode code hwell hclosed hbipartite)
        count).right.length))
    (rename : Equiv.Perm (Fin
      ((appendIsolatedLeftRows
        (recoverClosedRawCode code hwell hclosed hbipartite)
        count).permuteWholeRows leftPerm rightPerm).edgeCount))
    (hleft :
      let raw := recoverClosedRawCode code hwell hclosed hbipartite
      let final := ((appendIsolatedLeftRows raw count).permuteWholeRows
        leftPerm rightPerm).renameEdges rename
      ∀ edge : Fin final.edgeCount,
        (sidePorts final.left).count edge = 1) :
    let raw := recoverClosedRawCode code hwell hclosed hbipartite
    let rightIndex := Fin.cast
      (recoverClosedRawCode_rowCounts code hwell hclosed hbipartite).2.symm
      ((labelledSideVertexEquiv code true) right)
    let leftIndex := Fin.cast
      (recoverClosedRawCode_rowCounts code hwell hclosed hbipartite).1.symm
      ((labelledSideVertexEquiv code false) left)
    let padded := appendIsolatedLeftRows raw count
    let final := (padded.permuteWholeRows leftPerm rightPerm).renameEdges rename
    ∃ paddedLeft : Fin padded.left.length,
      ∃ paddedRight : Fin padded.right.length,
        paddedLeft.val = leftIndex.val ∧
        paddedRight.val = rightIndex.val ∧
        ∃ newLeft : Fin final.left.length,
          ∃ newRight : Fin final.right.length,
            newLeft.val = (leftPerm paddedLeft).val ∧
            newRight.val = (rightPerm paddedRight).val ∧
            ∃ newRightPort : Fin (final.right.get newRight).ports.length,
              newRightPort.val = (Fin.rev rightPort).val ∧
              ((caiFuReverseIncidence final.toNumeric).constraints[
                  newRight.val]?.map fun row =>
                  row.scope[newRightPort.val]?) = some (some newLeft.val) := by
  dsimp only at hleft ⊢
  obtain ⟨recoveredRightPort, recoveredLeftPort,
      hrightPort, hleftPort, hpaired⟩ :=
    recoverClosedRawCode_pairedPorts code hwell hclosed hbipartite
      right left rightPort leftPort hpair
  obtain ⟨paddedLeft, paddedRight, hpaddedLeft, hpaddedRight,
      newLeft, newRight, hnewLeft, hnewRight, newRightPort,
      hnewRightPort, hscope⟩ :=
    caiFuReverseIncidence_scopeAfterPaddingRenumbering
      (recoverClosedRawCode code hwell hclosed hbipartite) count
      leftPerm rightPerm rename
      (Fin.cast
        (recoverClosedRawCode_rowCounts code hwell hclosed hbipartite).1.symm
        ((labelledSideVertexEquiv code false) left))
      (Fin.cast
        (recoverClosedRawCode_rowCounts code hwell hclosed hbipartite).2.symm
        ((labelledSideVertexEquiv code true) right))
      recoveredLeftPort recoveredRightPort hpaired.symm hleft
  exact ⟨paddedLeft, paddedRight, hpaddedLeft, hpaddedRight,
    newLeft, newRight, hnewLeft, hnewRight, newRightPort,
    hnewRightPort.trans hrightPort, hscope⟩

end SymPlGH.Bridge
