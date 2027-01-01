module

public import SymPlGH.Statement.DisjointUnion

/-!
# Edge-name permutation of concrete bipartite codes

An edge-name permutation changes each port reference and retains both row
lists, their labels, and their port order. This operation is useful for
normalizing gadget interfaces without changing the Holant value.
-/

@[expose] public section

namespace SymPlGH.Statement

/-- Renaming edges by the identity keeps a row. -/
@[simp] theorem Row.mapEdges_id {e : ℕ} (row : Row e) :
    row.mapEdges id = row := by
  cases row
  simp [Row.mapEdges]

/-- Rename the edges of a code by a permutation. -/
def RawCode.renameEdges (code : RawCode)
    (rename : Equiv.Perm (Fin code.edgeCount)) : RawCode where
  edgeCount := code.edgeCount
  left := code.left.map (Row.mapEdges rename)
  right := code.right.map (Row.mapEdges rename)

/-- Renaming edges keeps the edge count. -/
@[simp] theorem RawCode.renameEdges_edgeCount (code : RawCode)
    (rename : Equiv.Perm (Fin code.edgeCount)) :
    (code.renameEdges rename).edgeCount = code.edgeCount := rfl

/-- Renaming edges renames each left row. -/
@[simp] theorem RawCode.renameEdges_left (code : RawCode)
    (rename : Equiv.Perm (Fin code.edgeCount)) :
    (code.renameEdges rename).left =
      code.left.map (Row.mapEdges rename) := rfl

/-- Renaming edges renames each right row. -/
@[simp] theorem RawCode.renameEdges_right (code : RawCode)
    (rename : Equiv.Perm (Fin code.edgeCount)) :
    (code.renameEdges rename).right =
      code.right.map (Row.mapEdges rename) := rfl

/-- Renaming edges by the identity keeps the code. -/
@[simp] theorem RawCode.renameEdges_refl (code : RawCode) :
    code.renameEdges (Equiv.refl (Fin code.edgeCount)) = code := by
  cases code with
  | mk edgeCount left right =>
      have hmap : Row.mapEdges (id : Fin edgeCount → Fin edgeCount) = id := by
        funext row
        exact Row.mapEdges_id row
      simp [RawCode.renameEdges, hmap]

/-- Renaming edges twice is renaming by the composite. -/
theorem RawCode.renameEdges_comp (code : RawCode)
    (first second : Equiv.Perm (Fin code.edgeCount)) :
    (code.renameEdges first).renameEdges second =
      code.renameEdges (first.trans second) := by
  cases code with
  | mk edgeCount left right =>
      simp [RawCode.renameEdges, Row.mapEdges,
        List.map_map, Function.comp_def]
      constructor <;> intro row hrow edge hedge <;> rfl

/-- Renaming edges and then by the inverse returns the code. -/
@[simp] theorem RawCode.renameEdges_symm (code : RawCode)
    (rename : Equiv.Perm (Fin code.edgeCount)) :
    (code.renameEdges rename).renameEdges rename.symm = code := by
  rw [RawCode.renameEdges_comp]
  simp

/-- Every valid input stays valid when its edge names are permuted. -/
theorem RawCode.renameEdges_wellFormed {K : Type} {d : ℕ}
    (palette : Palette K d) (code : RawCode)
    (rename : Equiv.Perm (Fin code.edgeCount))
    (hwell : code.WellFormed palette) :
    (code.renameEdges rename).WellFormed palette := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro row hrow
    change row ∈ code.left.map (Row.mapEdges rename) at hrow
    obtain ⟨old, hmem, rfl⟩ := List.mem_map.mp hrow
    exact (Row.valid_mapEdges _ _ _).2 (hwell.1 old hmem)
  · intro row hrow
    change row ∈ code.right.map (Row.mapEdges rename) at hrow
    obtain ⟨old, hmem, rfl⟩ := List.mem_map.mp hrow
    exact (Row.valid_mapEdges _ _ _).2 (hwell.2.1 old hmem)
  · intro edge
    change Fin code.edgeCount at edge
    change (sidePorts (code.left.map (Row.mapEdges rename))).count edge = 1
    have h := List.count_map_of_injective
      (sidePorts code.left) rename rename.injective
      (rename.symm edge)
    rw [rename.apply_symm_apply] at h
    simpa only [sidePorts_mapEdges]
      using h.trans (hwell.2.2.1 (rename.symm edge))
  · intro edge
    change Fin code.edgeCount at edge
    change (sidePorts (code.right.map (Row.mapEdges rename))).count edge = 1
    have h := List.count_map_of_injective
      (sidePorts code.right) rename rename.injective
      (rename.symm edge)
    rw [rename.apply_symm_apply] at h
    simpa only [sidePorts_mapEdges]
      using h.trans (hwell.2.2.2 (rename.symm edge))

/-- Renaming edges leaves the number of nonempty rows unchanged. -/
theorem RawCode.activeVertexCount_renameEdges (code : RawCode)
    (rename : Equiv.Perm (Fin code.edgeCount)) :
    activeVertexCount (code.renameEdges rename) =
      activeVertexCount code := by
  exact congrArg₂ Nat.add
    (activeRows_mapEdges code.left rename)
    (activeRows_mapEdges code.right rename)

/-- Exact Holant evaluation is invariant under an edge-name permutation. -/
theorem holant_renameEdges {K : Type} [CommSemiring K] {d : ℕ}
    (palette : Palette K d) (code : RawCode)
    (rename : Equiv.Perm (Fin code.edgeCount)) :
    holant palette (code.renameEdges rename) =
      holant palette code := by
  classical
  let assignmentEquiv :
      (Fin code.edgeCount → Fin d) ≃
        (Fin code.edgeCount → Fin d) :=
    Equiv.arrowCongr rename.symm (Equiv.refl (Fin d))
  unfold holant
  change (∑ assignment : Fin code.edgeCount → Fin d,
      ((code.left.map (Row.mapEdges rename)).map
        (rowValue palette.left assignment)).prod *
      ((code.right.map (Row.mapEdges rename)).map
        (rowValue palette.right assignment)).prod) = _
  refine Fintype.sum_equiv assignmentEquiv _ _ ?_
  intro assignment
  have hequiv : assignmentEquiv assignment = assignment ∘ rename := by
    rfl
  rw [hequiv]
  simp [List.map_map, rowValue_mapEdges, Function.comp_def]

end SymPlGH.Statement
