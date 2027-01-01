module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityPhysicalSurvivors

/-!
# Literal physical rows after a selected right equality fusion

The two selected right-major edges disappear. The surviving old edges
retain their order and receive the canonical two-position shift. At the
retained variable, the two old cyclic rows are cut immediately after
their respective selected edges and joined. The removed variable keeps
an empty left row, matching the numeric compiler's retained isolated
variable slot. This file defines the physical output word; its plane
certificate is proved separately.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

/-- Restrict one old port to the survivor edge set and rename it to its
new right-major edge ID. -/
def rightEqualitySurvivingPort
    (edgeCount blockStart : ℕ) (hbinary : blockStart + 1 < edgeCount)
    (edge : Fin edgeCount) : Option (Fin (edgeCount - 2)) :=
  if h : edge.val ≠ blockStart ∧ edge.val ≠ blockStart + 1 then
    some (rightEqualityNewEdge edgeCount blockStart hbinary ⟨edge, h⟩)
  else none

/-- An edge other than the two merged edges `blockStart` and `blockStart + 1` has as surviving port
    its new edge. -/
@[simp] theorem rightEqualitySurvivingPort_of_survivor
    (edgeCount blockStart : ℕ) (hbinary : blockStart + 1 < edgeCount)
    (edge : {old : Fin edgeCount // old.val ≠ blockStart ∧
      old.val ≠ blockStart + 1}) :
    rightEqualitySurvivingPort edgeCount blockStart hbinary edge.val =
      some (rightEqualityNewEdge edgeCount blockStart hbinary edge) := by
  simp [rightEqualitySurvivingPort, edge.property]

/-- A cyclic rotation changes only the starting corner of a row. -/
theorem rightEquality_rotateLeft_perm
    {α : Type*} (ports : List α) (offset : ℕ) :
    (ports.rotateLeft offset).Perm ports := by
  change (if ports.length ≤ 1 then ports else
    ports.drop (offset % ports.length) ++
      ports.take (offset % ports.length)).Perm ports
  split_ifs with h
  · rfl
  · exact List.perm_append_comm.trans
      (by rw [List.take_append_drop])

/-- Erase the two selected ports of one physical row and rename every
other port by the canonical survivor numbering. -/
def rightEqualitySurvivingPorts
    (edgeCount blockStart : ℕ) (hbinary : blockStart + 1 < edgeCount)
    (ports : List (Fin edgeCount)) : List (Fin (edgeCount - 2)) :=
  ports.filterMap (rightEqualitySurvivingPort edgeCount blockStart hbinary)

/-- A cyclic cut immediately after the selected port, with the selected
edge removed and all other edge names reindexed. -/
def rightEqualityCutAfterPort
    (edgeCount blockStart : ℕ) (hbinary : blockStart + 1 < edgeCount)
    (ports : List (Fin edgeCount)) (selected : Fin edgeCount) :
    List (Fin (edgeCount - 2)) :=
  rightEqualitySurvivingPorts edgeCount blockStart hbinary
    (ports.rotateLeft (ports.idxOf selected + 1))

/-- The selected-port cut preserves the entire surviving edge
multiset, independently of where the selected port sits in the row. -/
theorem rightEqualityCutAfterPort_perm_surviving
    (edgeCount blockStart : ℕ) (hbinary : blockStart + 1 < edgeCount)
    (ports : List (Fin edgeCount)) (selected : Fin edgeCount) :
    (rightEqualityCutAfterPort edgeCount blockStart hbinary
      ports selected).Perm
      (rightEqualitySurvivingPorts edgeCount blockStart hbinary ports) := by
  exact (rightEquality_rotateLeft_perm ports
    (ports.idxOf selected + 1)).filterMap
      (rightEqualitySurvivingPort edgeCount blockStart hbinary)

/-- The source row after the selected two-edge block is deleted. -/
def rightEqualitySurvivingRow
    (edgeCount blockStart : ℕ) (hbinary : blockStart + 1 < edgeCount)
    (row : Row edgeCount) : Row (edgeCount - 2) where
  label := row.label
  ports := rightEqualitySurvivingPorts edgeCount blockStart hbinary row.ports

/-- Left rows after the first variable absorbs the second. -/
def rightEqualitySpliceLeftRows
    (base : RawCode)
    (blockStart : ℕ) (hbinary : blockStart + 1 < base.edgeCount)
    (first second : Fin base.left.length) :
    List (Row (base.edgeCount - 2)) :=
  List.ofFn fun index : Fin base.left.length =>
    if index = first then
      { label := (base.left.get first).label
        ports :=
          rightEqualityCutAfterPort base.edgeCount blockStart hbinary
              (base.left.get first).ports
              ⟨blockStart, by omega⟩ ++
          rightEqualityCutAfterPort base.edgeCount blockStart hbinary
              (base.left.get second).ports
              ⟨blockStart + 1, hbinary⟩ }
    else if index = second then
      { label := (base.left.get second).label, ports := [] }
    else rightEqualitySurvivingRow base.edgeCount blockStart hbinary
      (base.left.get index)

/-- Right rows after the selected equality row is removed. -/
def rightEqualitySpliceRightRows
    (base : RawCode)
    (blockStart : ℕ) (hbinary : blockStart + 1 < base.edgeCount)
    (selected : Fin base.right.length) :
    List (Row (base.edgeCount - 2)) :=
  (base.right.eraseIdx selected.val).map
    (rightEqualitySurvivingRow base.edgeCount blockStart hbinary)

/-- A physical candidate for one EQ₂ contraction. The first left row
is the joined variable and the second becomes an isolated placeholder.
The supplied indices and edge positions are certified by the source
incidence theorem at the caller. -/
def rightEqualityPhysicalSpliceCode
    (base : RawCode)
    (blockStart : ℕ) (hbinary : blockStart + 1 < base.edgeCount)
    (selected : Fin base.right.length)
    (first second : Fin base.left.length) : RawCode where
  edgeCount := base.edgeCount - 2
  left := rightEqualitySpliceLeftRows base blockStart hbinary first second
  right := rightEqualitySpliceRightRows base blockStart hbinary selected

/-- The splice code has two fewer edges than the base code. -/
@[simp] theorem rightEqualityPhysicalSpliceCode_edgeCount
    (base : RawCode) (blockStart : ℕ)
    (hbinary : blockStart + 1 < base.edgeCount)
    (selected : Fin base.right.length)
    (first second : Fin base.left.length) :
    (rightEqualityPhysicalSpliceCode base blockStart hbinary
      selected first second).edgeCount = base.edgeCount - 2 := rfl

/-- The splice code has as many left rows as the base code. -/
@[simp] theorem rightEqualityPhysicalSpliceCode_left_length
    (base : RawCode) (blockStart : ℕ)
    (hbinary : blockStart + 1 < base.edgeCount)
    (selected : Fin base.right.length)
    (first second : Fin base.left.length) :
    (rightEqualityPhysicalSpliceCode base blockStart hbinary
      selected first second).left.length = base.left.length := by
  simp [rightEqualityPhysicalSpliceCode, rightEqualitySpliceLeftRows]

/-- The splice code has one right row fewer than the base code. -/
@[simp] theorem rightEqualityPhysicalSpliceCode_right_length
    (base : RawCode) (blockStart : ℕ)
    (hbinary : blockStart + 1 < base.edgeCount)
    (selected : Fin base.right.length)
    (first second : Fin base.left.length) :
    (rightEqualityPhysicalSpliceCode base blockStart hbinary
      selected first second).right.length = base.right.length - 1 := by
  simp [rightEqualityPhysicalSpliceCode, rightEqualitySpliceRightRows,
    List.length_eraseIdx_of_lt selected.isLt]

/-- The retained variable's physical row is literally the two cut
cyclic rows, in their ordered source-port orientation. -/
theorem rightEqualityPhysicalSpliceCode_firstRow_ports
    (base : RawCode) (blockStart : ℕ)
    (hbinary : blockStart + 1 < base.edgeCount)
    (selected : Fin base.right.length)
    (first second : Fin base.left.length) :
    ((rightEqualityPhysicalSpliceCode base blockStart hbinary
      selected first second).left[first.val]?).map Row.ports =
        some (
          rightEqualityCutAfterPort base.edgeCount blockStart hbinary
            (base.left.get first).ports ⟨blockStart, by omega⟩ ++
          rightEqualityCutAfterPort base.edgeCount blockStart hbinary
            (base.left.get second).ports ⟨blockStart + 1, hbinary⟩) := by
  change (rightEqualitySpliceLeftRows base blockStart hbinary first second)[
    first.val]?.map Row.ports = _
  simp only [rightEqualitySpliceLeftRows]
  rw [List.getElem?_ofFn]
  simp [first.isLt]

/-- The removed numeric variable is retained as a zero-port row. -/
theorem rightEqualityPhysicalSpliceCode_secondRow_ports
    (base : RawCode) (blockStart : ℕ)
    (hbinary : blockStart + 1 < base.edgeCount)
    (selected : Fin base.right.length)
    (first second : Fin base.left.length)
    (hne : first ≠ second) :
    ((rightEqualityPhysicalSpliceCode base blockStart hbinary
      selected first second).left[second.val]?).map Row.ports =
        some [] := by
  change (rightEqualitySpliceLeftRows base blockStart hbinary first second)[
    second.val]?.map Row.ports = _
  simp only [rightEqualitySpliceLeftRows]
  rw [List.getElem?_ofFn]
  simp [second.isLt, Ne.symm hne]

/-- All other variable rows retain their source cyclic order, with
only the two selected physical edge IDs removed and reindexed. -/
theorem rightEqualityPhysicalSpliceCode_otherRow_ports
    (base : RawCode) (blockStart : ℕ)
    (hbinary : blockStart + 1 < base.edgeCount)
    (selected : Fin base.right.length)
    (first second index : Fin base.left.length)
    (hfirst : index ≠ first) (hsecond : index ≠ second) :
    ((rightEqualityPhysicalSpliceCode base blockStart hbinary
      selected first second).left[index.val]?).map Row.ports =
        some (rightEqualitySurvivingPorts base.edgeCount
          blockStart hbinary (base.left.get index).ports) := by
  change (rightEqualitySpliceLeftRows base blockStart hbinary first second)[
    index.val]?.map Row.ports = _
  simp only [rightEqualitySpliceLeftRows]
  rw [List.getElem?_ofFn]
  simp [index.isLt, hfirst, hsecond,
    rightEqualitySurvivingRow]

/-- The complete right-shore word is the old right-shore word with
the selected row removed and its surviving edge IDs reindexed. -/
theorem rightEqualityPhysicalSpliceCode_rightPorts
    (base : RawCode) (blockStart : ℕ)
    (hbinary : blockStart + 1 < base.edgeCount)
    (selected : Fin base.right.length)
    (first second : Fin base.left.length) :
    sidePorts (rightEqualityPhysicalSpliceCode base blockStart hbinary
      selected first second).right =
      (sidePorts (base.right.eraseIdx selected.val)).filterMap
        (rightEqualitySurvivingPort base.edgeCount blockStart hbinary) := by
  simp only [rightEqualityPhysicalSpliceCode, rightEqualitySpliceRightRows,
    sidePorts, List.flatMap_map, rightEqualitySurvivingRow,
    rightEqualitySurvivingPorts, List.filterMap_flatMap]

end SymPlGH.Bridge
