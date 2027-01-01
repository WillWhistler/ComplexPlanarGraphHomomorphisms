module

public import SymPlGH.Bridge.RawCodeWholeRowPermutation
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuReverseConstraintPortOwner

/-!
# Physical pairing under row and edge renumbering

The two shores may be reordered independently and every edge renamed.
An originally paired pair of ordered ports still names the same edge.
These statements retain numerical port positions, including repeated
scope variables and parallel edges.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

/-- Permuting whole rows transports the paired ports. -/
theorem rawCodeWholeRowPerm_pairedPorts
    (code : RawCode)
    (leftPerm : Equiv.Perm (Fin code.left.length))
    (rightPerm : Equiv.Perm (Fin code.right.length))
    (left : Fin code.left.length)
    (right : Fin code.right.length)
    (leftPort : Fin (code.left.get left).ports.length)
    (rightPort : Fin (code.right.get right).ports.length)
    (hpair : (code.left.get left).ports.get leftPort =
      (code.right.get right).ports.get rightPort) :
    let moved := code.permuteWholeRows leftPerm rightPerm
    let movedLeft := Fin.cast
      (code.permuteWholeRows_left_length leftPerm rightPerm).symm
      (leftPerm left)
    let movedRight := Fin.cast
      (code.permuteWholeRows_right_length leftPerm rightPerm).symm
      (rightPerm right)
    ∃ movedLeftPort : Fin (moved.left.get movedLeft).ports.length,
      ∃ movedRightPort : Fin (moved.right.get movedRight).ports.length,
        movedLeftPort.val = leftPort.val ∧
        movedRightPort.val = rightPort.val ∧
        (moved.left.get movedLeft).ports.get movedLeftPort =
          (moved.right.get movedRight).ports.get movedRightPort := by
  dsimp only
  rw [code.permuteWholeRows_left_get leftPerm rightPerm left,
    code.permuteWholeRows_right_get leftPerm rightPerm right]
  exact ⟨leftPort, rightPort, rfl, rfl, hpair⟩

/-- Appending zero-port left rows retains every existing paired port.
The old right row and both local port positions are unchanged. -/
theorem appendIsolatedLeftRows_pairedPorts
    (code : RawCode) (count : ℕ)
    (left : Fin code.left.length)
    (right : Fin code.right.length)
    (leftPort : Fin (code.left.get left).ports.length)
    (rightPort : Fin (code.right.get right).ports.length)
    (hpair : (code.left.get left).ports.get leftPort =
      (code.right.get right).ports.get rightPort) :
    let padded := appendIsolatedLeftRows code count
    ∃ paddedLeft : Fin padded.left.length,
      ∃ paddedRight : Fin padded.right.length,
        paddedLeft.val = left.val ∧ paddedRight.val = right.val ∧
        ∃ paddedLeftPort : Fin (padded.left.get paddedLeft).ports.length,
          ∃ paddedRightPort : Fin (padded.right.get paddedRight).ports.length,
            paddedLeftPort.val = leftPort.val ∧
            paddedRightPort.val = rightPort.val ∧
            (padded.left.get paddedLeft).ports.get paddedLeftPort =
              (padded.right.get paddedRight).ports.get paddedRightPort := by
  dsimp only
  let paddedLeft : Fin (appendIsolatedLeftRows code count).left.length :=
    ⟨left.val, by simp only [appendIsolatedLeftRows, List.length_append,
      List.length_replicate]; omega⟩
  let paddedRight : Fin (appendIsolatedLeftRows code count).right.length :=
    ⟨right.val, by simp [appendIsolatedLeftRows, right.isLt]⟩
  refine ⟨paddedLeft, paddedRight, rfl, rfl, ?_⟩
  have hleft : (appendIsolatedLeftRows code count).left.get paddedLeft =
      code.left.get left := by
    simp [paddedLeft, appendIsolatedLeftRows, List.get_eq_getElem]
  have hright : (appendIsolatedLeftRows code count).right.get paddedRight =
      code.right.get right := by
    simp [paddedRight, appendIsolatedLeftRows, List.get_eq_getElem]
  rw [hleft, hright]
  exact ⟨leftPort, rightPort, rfl, rfl, hpair⟩

/-- Renaming the edges transports the paired ports. -/
theorem rawCodeRenameEdges_pairedPorts
    (code : RawCode)
    (rename : Equiv.Perm (Fin code.edgeCount))
    (left : Fin code.left.length)
    (right : Fin code.right.length)
    (leftPort : Fin (code.left.get left).ports.length)
    (rightPort : Fin (code.right.get right).ports.length)
    (hpair : (code.left.get left).ports.get leftPort =
      (code.right.get right).ports.get rightPort) :
    let moved := code.renameEdges rename
    ∃ movedLeft : Fin moved.left.length,
      ∃ movedRight : Fin moved.right.length,
        movedLeft.val = left.val ∧ movedRight.val = right.val ∧
        ∃ movedLeftPort : Fin (moved.left.get movedLeft).ports.length,
          ∃ movedRightPort : Fin (moved.right.get movedRight).ports.length,
            movedLeftPort.val = leftPort.val ∧
            movedRightPort.val = rightPort.val ∧
            (moved.left.get movedLeft).ports.get movedLeftPort =
              (moved.right.get movedRight).ports.get movedRightPort := by
  dsimp only
  let movedLeft : Fin (code.renameEdges rename).left.length :=
    ⟨left.val, by simp [RawCode.renameEdges, left.isLt]⟩
  let movedRight : Fin (code.renameEdges rename).right.length :=
    ⟨right.val, by simp [RawCode.renameEdges, right.isLt]⟩
  refine ⟨movedLeft, movedRight, rfl, rfl, ?_⟩
  have hleft : (code.renameEdges rename).left.get movedLeft =
      (code.left.get left).mapEdges rename := by
    simp [movedLeft, RawCode.renameEdges, List.get_eq_getElem]
  have hright : (code.renameEdges rename).right.get movedRight =
      (code.right.get right).mapEdges rename := by
    simp [movedRight, RawCode.renameEdges, List.get_eq_getElem]
  rw [hleft, hright]
  let movedLeftPort : Fin ((code.left.get left).mapEdges rename).ports.length :=
    Fin.cast (Row.mapEdges_ports_length rename (code.left.get left)).symm leftPort
  let movedRightPort : Fin ((code.right.get right).mapEdges rename).ports.length :=
    Fin.cast (Row.mapEdges_ports_length rename (code.right.get right)).symm rightPort
  refine ⟨movedLeftPort, movedRightPort, rfl, rfl, ?_⟩
  simpa [Row.mapEdges, movedLeftPort, movedRightPort,
    List.get_eq_getElem, Fin.cast] using congrArg rename hpair

/-- A paired source port retains its extracted CSP variable after both
vertex shores and every edge are renumbered. The result records the
actual target row indices and their original local port positions. -/
theorem caiFuReverseIncidence_scopeAfterRenumbering
    (code : RawCode)
    (leftPerm : Equiv.Perm (Fin code.left.length))
    (rightPerm : Equiv.Perm (Fin code.right.length))
    (rename : Equiv.Perm
      (Fin (code.permuteWholeRows leftPerm rightPerm).edgeCount))
    (left : Fin code.left.length)
    (right : Fin code.right.length)
    (leftPort : Fin (code.left.get left).ports.length)
    (rightPort : Fin (code.right.get right).ports.length)
    (hpair : (code.left.get left).ports.get leftPort =
      (code.right.get right).ports.get rightPort)
    (hleft :
      let final := (code.permuteWholeRows leftPerm rightPerm).renameEdges
        rename
      ∀ edge : Fin final.edgeCount,
        (sidePorts final.left).count edge = 1) :
    let final := (code.permuteWholeRows leftPerm rightPerm).renameEdges rename
    ∃ newLeft : Fin final.left.length,
      ∃ newRight : Fin final.right.length,
        newLeft.val = (leftPerm left).val ∧
        newRight.val = (rightPerm right).val ∧
        ∃ newRightPort : Fin (final.right.get newRight).ports.length,
          newRightPort.val = rightPort.val ∧
          ((caiFuReverseIncidence final.toNumeric).constraints[
              newRight.val]?.map fun row =>
              row.scope[newRightPort.val]?) = some (some newLeft.val) := by
  dsimp only at hleft ⊢
  obtain ⟨movedLeftPort, movedRightPort, hleftPortVal,
      hrightPortVal, hmovedPair⟩ :=
    rawCodeWholeRowPerm_pairedPorts code leftPerm rightPerm left right
      leftPort rightPort hpair
  let moved := code.permuteWholeRows leftPerm rightPerm
  let movedLeft := Fin.cast
    (code.permuteWholeRows_left_length leftPerm rightPerm).symm
    (leftPerm left)
  let movedRight := Fin.cast
    (code.permuteWholeRows_right_length leftPerm rightPerm).symm
    (rightPerm right)
  obtain ⟨newLeft, newRight, hnewLeft, hnewRight,
      newLeftPort, newRightPort, hnewLeftPort, hnewRightPort,
      hnewPair⟩ :=
    rawCodeRenameEdges_pairedPorts moved rename movedLeft movedRight
      movedLeftPort movedRightPort hmovedPair
  refine ⟨newLeft, newRight, ?_, ?_, newRightPort, ?_, ?_⟩
  · exact hnewLeft.trans rfl
  · exact hnewRight.trans rfl
  · exact hnewRightPort.trans hrightPortVal
  · exact caiFuReverseIncidence_scopeAt_of_pairedPorts _ hleft
      newRight newRightPort newLeft newLeftPort hnewPair.symm

/-- The complete geometric readout used by the mixed physical printer:
first append isolated circle-variable rows, then reorder both shores,
and finally name edges by right-major scope positions. -/
theorem caiFuReverseIncidence_scopeAfterPaddingRenumbering
    (code : RawCode) (count : ℕ)
    (leftPerm : Equiv.Perm (Fin (appendIsolatedLeftRows code count).left.length))
    (rightPerm : Equiv.Perm (Fin (appendIsolatedLeftRows code count).right.length))
    (rename : Equiv.Perm (Fin
      ((appendIsolatedLeftRows code count).permuteWholeRows
        leftPerm rightPerm).edgeCount))
    (left : Fin code.left.length)
    (right : Fin code.right.length)
    (leftPort : Fin (code.left.get left).ports.length)
    (rightPort : Fin (code.right.get right).ports.length)
    (hpair : (code.left.get left).ports.get leftPort =
      (code.right.get right).ports.get rightPort)
    (hleft :
      let final := ((appendIsolatedLeftRows code count).permuteWholeRows
        leftPerm rightPerm).renameEdges rename
      ∀ edge : Fin final.edgeCount,
        (sidePorts final.left).count edge = 1) :
    let padded := appendIsolatedLeftRows code count
    let final := (padded.permuteWholeRows leftPerm rightPerm).renameEdges rename
    ∃ paddedLeft : Fin padded.left.length,
      ∃ paddedRight : Fin padded.right.length,
        paddedLeft.val = left.val ∧ paddedRight.val = right.val ∧
        ∃ newLeft : Fin final.left.length,
          ∃ newRight : Fin final.right.length,
            newLeft.val = (leftPerm paddedLeft).val ∧
            newRight.val = (rightPerm paddedRight).val ∧
            ∃ newRightPort : Fin (final.right.get newRight).ports.length,
              newRightPort.val = rightPort.val ∧
              ((caiFuReverseIncidence final.toNumeric).constraints[
                  newRight.val]?.map fun row =>
                  row.scope[newRightPort.val]?) = some (some newLeft.val) := by
  dsimp only at hleft ⊢
  obtain ⟨paddedLeft, paddedRight, hpaddedLeft, hpaddedRight,
      paddedLeftPort, paddedRightPort, hpaddedLeftPort,
      hpaddedRightPort, hpaddedPair⟩ :=
    appendIsolatedLeftRows_pairedPorts code count left right
      leftPort rightPort hpair
  obtain ⟨newLeft, newRight, hnewLeft, hnewRight, newRightPort,
      hnewRightPort, hscope⟩ :=
    caiFuReverseIncidence_scopeAfterRenumbering
      (appendIsolatedLeftRows code count) leftPerm rightPerm rename
      paddedLeft paddedRight paddedLeftPort paddedRightPort
      hpaddedPair hleft
  exact ⟨paddedLeft, paddedRight, hpaddedLeft, hpaddedRight,
    newLeft, newRight, hnewLeft, hnewRight, newRightPort,
    hnewRightPort.trans hpaddedRightPort, hscope⟩

end SymPlGH.Bridge
