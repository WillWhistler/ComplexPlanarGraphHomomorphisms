module

public import SymPlGH.Statement.RawCodeLabelRenamingPlane

/-!
# Plane maps ignore rowwise signature labels

The ordered-port rotation system uses each vertex row's ports and
shore, but never its signature label. The label may therefore be
chosen separately at every vertex, including vertices that originally
shared a label.
-/

@[expose] public section

namespace SymPlGH.Statement

/-- Replace the labels independently at each row, keeping every
ordered port list and physical edge name. -/
def RawCode.mapRowLabels (code : RawCode)
    (left right : Row code.edgeCount → ℕ) : RawCode where
  edgeCount := code.edgeCount
  left := code.left.map fun row =>
    row.mapLabel (fun _ => left row)
  right := code.right.map fun row =>
    row.mapLabel (fun _ => right row)

/-- Rowwise relabelling keeps the edge count. -/
@[simp] theorem RawCode.mapRowLabels_edgeCount
    (code : RawCode) (left right : Row code.edgeCount → ℕ) :
    (code.mapRowLabels left right).edgeCount = code.edgeCount := rfl

/-- Relabelling the rows of a raw code leaves the ports of its left side unchanged. -/
@[simp] theorem RawCode.sidePorts_mapRowLabels_left
    (code : RawCode) (left right : Row code.edgeCount → ℕ) :
    sidePorts (code.mapRowLabels left right).left =
      sidePorts code.left := by
  simp [RawCode.mapRowLabels, sidePorts, List.flatMap_map,
    Row.mapLabel]

/-- Relabelling the rows of a raw code leaves the ports of its right side unchanged. -/
@[simp] theorem RawCode.sidePorts_mapRowLabels_right
    (code : RawCode) (left right : Row code.edgeCount → ℕ) :
    sidePorts (code.mapRowLabels left right).right =
      sidePorts code.right := by
  simp [RawCode.mapRowLabels, sidePorts, List.flatMap_map,
    Row.mapLabel]

private theorem rotationMatches_mapRowLabels
    (code : RawCode) (left right : Row code.edgeCount → ℕ)
    (rotation : Equiv.Perm (Dart code)) :
    RotationMatches (code.mapRowLabels left right) rotation ↔
      RotationMatches code rotation := by
  constructor
  · rintro ⟨hleft, hright⟩
    constructor
    · intro row hrow index
      have h := hleft (row.mapLabel (fun _ => left row))
        (List.mem_map.mpr ⟨row, hrow, rfl⟩) index
      exact h
    · intro row hrow index
      have h := hright (row.mapLabel (fun _ => right row))
        (List.mem_map.mpr ⟨row, hrow, rfl⟩) index
      exact h
  · rintro ⟨hleft, hright⟩
    constructor
    · intro row hrow index
      obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hrow
      exact hleft old hold index
    · intro row hrow index
      obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hrow
      exact hright old hold index

private theorem filteredRowwiseLabels_length
    {e : ℕ} (f : Row e → ℕ) (rows : List (Row e)) :
    ((rows.map fun row => row.mapLabel (fun _ => f row)).filter
      (fun row => !row.ports.isEmpty)).length =
    (rows.filter (fun row => !row.ports.isEmpty)).length := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
      by_cases h : row.ports = []
      · simpa [Row.mapLabel, h] using ih
      · simpa [Row.mapLabel, h] using congrArg Nat.succ ih

/-- Rowwise relabelling keeps the active vertex count. -/
@[simp] theorem RawCode.activeVertexCount_mapRowLabels
    (code : RawCode) (left right : Row code.edgeCount → ℕ) :
    activeVertexCount (code.mapRowLabels left right) =
      activeVertexCount code := by
  simp only [activeVertexCount, RawCode.mapRowLabels]
  rw [filteredRowwiseLabels_length left,
    filteredRowwiseLabels_length right]

/-- Rowwise label changes preserve the given planar embedding. -/
theorem RawCode.isPlane_mapRowLabels
    (code : RawCode) (left right : Row code.edgeCount → ℕ)
    (hplane : code.IsPlane) :
    (code.mapRowLabels left right).IsPlane := by
  obtain ⟨rotation, hrotation, heuler⟩ := hplane
  refine ⟨rotation, ?_, ?_⟩
  · exact (rotationMatches_mapRowLabels code left right rotation).2
      hrotation
  · change (activeVertexCount (code.mapRowLabels left right) : ℤ) -
        (code.edgeCount : ℤ) +
        (orbitCount code (facePerm code rotation) : ℤ) =
          2 * (componentCount code rotation : ℤ)
    rw [RawCode.activeVertexCount_mapRowLabels]
    exact heuler

end SymPlGH.Statement
