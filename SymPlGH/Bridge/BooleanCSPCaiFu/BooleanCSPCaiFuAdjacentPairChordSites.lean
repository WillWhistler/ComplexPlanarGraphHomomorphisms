module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuAdjacentFaceCorners
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPairChordChangedRotation
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuDoubleOnePairChordNumericProgram

/-!
# Literal pair-chord insertion sites for a right-vertex sector

The first left site is the predecessor of the first edge in its
variable row. The second site is the second edge itself. This is the
asymmetric corner choice dictated by the face walk around two
consecutive right ports. Distinct variable rows are necessary for
the pair-chord RawCode printer; two ports of one variable
have cancelling flips and need no binary row.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Source

/-- The unique left-row occurrence of a named right-row edge. -/
def caiFuLeftSiteOfRight
    (base : RawCode)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (right : RowPort base.right) : RowPort base.left :=
  (sidePortEquiv base.left hleft).symm
    (edgeAt base.right right)

/-- The left insertion site chosen for a right port carries the same edge as that port. -/
theorem caiFuLeftSiteOfRight_edge
    (base : RawCode)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (right : RowPort base.right) :
    edgeAt base.left (caiFuLeftSiteOfRight base hleft right) =
      edgeAt base.right right := by
  exact (sidePortEquiv base.left hleft).apply_symm_apply
    (edgeAt base.right right)

/-- The exact two old left-row positions to which the binary right
double-one row is attached. -/
noncomputable def caiFuAdjacentPairChordSites
    (base : RawCode)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (first second : RowPort base.right)
    (hdifferent :
      (caiFuLeftSiteOfRight base hleft first).1 ≠
        (caiFuLeftSiteOfRight base hleft second).1) :
    PairChordSelectedRows base := by
  let firstLeft := caiFuLeftSiteOfRight base hleft first
  let secondLeft := caiFuLeftSiteOfRight base hleft second
  let predecessor := (rotateRowPorts base.left).symm firstLeft
  refine ⟨predecessor.1, predecessor.2,
    secondLeft.1, secondLeft.2, ?_⟩
  have hrow : predecessor.1 = firstLeft.1 := by
    rcases firstLeft with ⟨row, port⟩
    rfl
  exact hrow.trans_ne hdifferent

private theorem pairChordFirstCorner_dart
    {base : RawCode} (sites : PairChordSelectedRows base)
    (rotation : Equiv.Perm (Dart base)) :
    sites.firstCorner rotation =
      dartEquiv base (sites.firstEdge, false) := by
  apply Fin.ext
  rw [dartEquiv_rank]
  rfl

private theorem pairChordSecondCorner_dart
    {base : RawCode} (sites : PairChordSelectedRows base)
    (rotation : Equiv.Perm (Dart base)) :
    sites.secondCorner rotation =
      dartEquiv base (sites.secondEdge, false) := by
  apply Fin.ext
  rw [dartEquiv_rank]
  rfl

/-- Every distinct-variable adjacent pair of right-row occurrences
has the exact same-face certificate required by the paid
pair-chord printer, with the source rotation's cyclic direction. -/
theorem caiFuAdjacentPairChordSites_sameFace
    (base : RawCode)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (hright : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1)
    (first second : RowPort base.right)
    (hconsecutive : rotateRowPorts base.right first = second)
    (hdifferent :
      (caiFuLeftSiteOfRight base hleft first).1 ≠
        (caiFuLeftSiteOfRight base hleft second).1) :
    let sites := caiFuAdjacentPairChordSites base hleft first second
      hdifferent
    let rotation := canonicalRotation base hleft hright
    let host := toMapCode base rotation
    (host.facePermutation (toMapCode_wellFormed base rotation)).SameCycle
      (host.rotation (sites.secondCorner rotation))
      (host.rotation (sites.firstCorner rotation)) := by
  dsimp only
  let rotation := canonicalRotation base hleft hright
  let host := toMapCode base rotation
  let firstLeft := caiFuLeftSiteOfRight base hleft first
  let secondLeft := caiFuLeftSiteOfRight base hleft second
  let predecessor := (rotateRowPorts base.left).symm firstLeft
  let sites := caiFuAdjacentPairChordSites base hleft first second
    hdifferent
  let firstRight : Fin host.dartCount :=
    dartEquiv base (edgeAt base.right first, true)
  let secondRight : Fin host.dartCount :=
    dartEquiv base (edgeAt base.right second, true)
  have hrightRotation : host.rotation firstRight = secondRight := by
    have hrow := rotation_right_port base rotation
      (canonicalRotation_matches base hleft hright) first
    rw [hconsecutive] at hrow
    simpa [host, firstRight, secondRight] using
      (toMapCode_rotation_dart base rotation
        (edgeAt base.right first, true)).trans
          (congrArg (dartEquiv base) hrow)
  have hfirstCorner : host.rotation
      (sites.firstCorner rotation) =
        host.pairing firstRight := by
    have hsite : sites.firstCorner rotation =
        dartEquiv base (edgeAt base.left predecessor, false) := by
      rw [pairChordFirstCorner_dart]
      congr 1
    have hpredecessor :
        rotateRowPorts base.left predecessor = firstLeft :=
      (rotateRowPorts base.left).apply_symm_apply firstLeft
    have hrow := rotation_left_port base rotation
      (canonicalRotation_matches base hleft hright) predecessor
    rw [hpredecessor] at hrow
    have hedge := caiFuLeftSiteOfRight_edge base hleft first
    rw [hsite]
    change (toMapCode base rotation).rotation
      (dartEquiv base (edgeAt base.left predecessor, false)) =
      (toMapCode base rotation).pairing
        (dartEquiv base (edgeAt base.right first, true))
    rw [toMapCode_rotation_dart, hrow, hedge,
      toMapCode_pairing_dart]
    rfl
  have hsecondCorner : sites.secondCorner rotation =
      host.pairing secondRight := by
    have hsite : sites.secondCorner rotation =
        dartEquiv base (edgeAt base.left secondLeft, false) := by
      rw [pairChordSecondCorner_dart]
      congr 1
    rw [hsite, caiFuLeftSiteOfRight_edge base hleft second]
    exact (toMapCode_pairing_dart base rotation
      (edgeAt base.right second, true)).symm
  exact adjacentRightSector_sameFace_of_selectedCorners
    host (toMapCode_wellFormed base rotation)
    firstRight secondRight (sites.firstCorner rotation)
    (sites.secondCorner rotation) hrightRotation
    hfirstCorner hsecondCorner

end SymPlGH.Bridge
