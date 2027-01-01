module

public import SymPlGH.Statement.RawCodeRowwiseLabelPlane

/-!
# Indexed right relabeling of a planar incidence code

A numeric CSP source identifies a right constraint by its physical row
position. Two different constraints may have identical port lists, so a
rowwise label function cannot assign their independent language labels.
Indexed relabeling preserves every ordered port list and the supplied
planar rotation system.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

/-- Change the right signature label by row index while retaining the
physical incidence graph and every left row. -/
def caiFuIndexedRightRelabel (code : RawCode)
    (label : ℕ → Row code.edgeCount → ℕ) : RawCode where
  edgeCount := code.edgeCount
  left := code.left
  right := code.right.mapIdx fun index row =>
    row.mapLabel (fun _ => label index row)

/-- Relabelling the right rows keeps the number of edges. -/
@[simp] theorem caiFuIndexedRightRelabel_edgeCount
    (code : RawCode) (label : ℕ → Row code.edgeCount → ℕ) :
    (caiFuIndexedRightRelabel code label).edgeCount =
      code.edgeCount := rfl

/-- Relabelling the right rows keeps the left rows. -/
@[simp] theorem caiFuIndexedRightRelabel_left
    (code : RawCode) (label : ℕ → Row code.edgeCount → ℕ) :
    (caiFuIndexedRightRelabel code label).left = code.left := rfl

/-- Relabelling the right rows keeps their number. -/
@[simp] theorem caiFuIndexedRightRelabel_right_length
    (code : RawCode) (label : ℕ → Row code.edgeCount → ℕ) :
    (caiFuIndexedRightRelabel code label).right.length =
      code.right.length := by
  simp [caiFuIndexedRightRelabel]

/-- After relabelling, the right row at `index` is the old row with label `label index` of that
    row. -/
@[simp] theorem caiFuIndexedRightRelabel_right_getElem
    (code : RawCode) (label : ℕ → Row code.edgeCount → ℕ)
    (index : ℕ) (hindex : index < code.right.length) :
    (caiFuIndexedRightRelabel code label).right[index]'(by
      simpa [caiFuIndexedRightRelabel] using hindex) =
      (code.right[index]).mapLabel
        (fun _ => label index code.right[index]) := by
  simp [caiFuIndexedRightRelabel, List.getElem_mapIdx]

private theorem sidePorts_indexedRightRelabel
    {edgeCount : ℕ} (rows : List (Row edgeCount))
    (label : ℕ → Row edgeCount → ℕ) :
    sidePorts (rows.mapIdx fun index row =>
      row.mapLabel (fun _ => label index row)) =
        sidePorts rows := by
  induction rows generalizing label with
  | nil => rfl
  | cons row rows ih =>
      simpa [List.mapIdx_cons, sidePorts, Row.mapLabel] using
        congrArg (row.ports ++ ·)
          (ih (fun index row => label (index + 1) row))

/-- Relabelling the right rows keeps their ports. -/
@[simp] theorem caiFuIndexedRightRelabel_sidePorts_right
    (code : RawCode) (label : ℕ → Row code.edgeCount → ℕ) :
    sidePorts (caiFuIndexedRightRelabel code label).right =
      sidePorts code.right := by
  exact sidePorts_indexedRightRelabel code.right label

private theorem activeRows_indexedRightRelabel
    {edgeCount : ℕ} (rows : List (Row edgeCount))
    (label : ℕ → Row edgeCount → ℕ) :
    ((rows.mapIdx fun index row =>
      row.mapLabel (fun _ => label index row)).filter
        (fun row => !row.ports.isEmpty)).length =
      (rows.filter (fun row => !row.ports.isEmpty)).length := by
  induction rows generalizing label with
  | nil => rfl
  | cons row rows ih =>
      by_cases hempty : row.ports.isEmpty
      · simpa [List.mapIdx_cons, Row.mapLabel, hempty] using
          ih (fun index row => label (index + 1) row)
      · simpa [List.mapIdx_cons, Row.mapLabel, hempty] using
          congrArg Nat.succ
            (ih (fun index row => label (index + 1) row))

/-- Relabelling the right rows keeps the number of active vertices. -/
@[simp] theorem caiFuIndexedRightRelabel_activeVertexCount
    (code : RawCode) (label : ℕ → Row code.edgeCount → ℕ) :
    activeVertexCount (caiFuIndexedRightRelabel code label) =
      activeVertexCount code := by
  simpa [activeVertexCount, caiFuIndexedRightRelabel] using
    congrArg (fun n =>
      (code.left.filter (fun row => !row.ports.isEmpty)).length + n)
      (activeRows_indexedRightRelabel code.right label)

/-- Indexed right label changes preserve any witnessed planar
embedding, including repeated and nullary right rows. -/
theorem caiFuIndexedRightRelabel_isPlane
    (code : RawCode) (label : ℕ → Row code.edgeCount → ℕ)
    (hplane : code.IsPlane) :
    (caiFuIndexedRightRelabel code label).IsPlane := by
  obtain ⟨rotation, hrotation, heuler⟩ := hplane
  refine ⟨rotation, ?_, ?_⟩
  · constructor
    · intro row hrow port
      change rotation (row.ports.get port, false) =
        (row.nextPort port, false)
      exact hrotation.1 row hrow port
    · intro row hrow port
      obtain ⟨index, hindex, rfl⟩ := List.mem_mapIdx.mp hrow
      change rotation (code.right[index].ports.get port, true) =
        (code.right[index].nextPort port, true)
      exact hrotation.2 code.right[index]
        (List.getElem_mem hindex) port
  · change (activeVertexCount
      (caiFuIndexedRightRelabel code label) : ℤ) -
      (code.edgeCount : ℤ) +
      (orbitCount code (facePerm code rotation) : ℤ) =
        2 * (componentCount code rotation : ℤ)
    rw [caiFuIndexedRightRelabel_activeVertexCount]
    exact heuler

end SymPlGH.Bridge
