module

public import SymPlGH.Bridge.Challenge.ChallengeRelabel
public import Mathlib.Data.List.NodupEquivFin

/-!
# Right-major names for a complete incidence code

The ordered right ports enumerate every edge exactly once. They therefore
define a permutation from the code's edge names to their positions in the
right-side row-major word. Renaming by this permutation preserves the
rotation system and makes the right-side port word the canonical range.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

/-- Rename each edge by its position in the flattened ordered right side. -/
noncomputable def rawCodeRightMajorPermutation
    (code : RawCode)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1) :
    Equiv.Perm (Fin code.edgeCount) :=
  (List.getEquivOfForallCountEqOne (sidePorts code.right) hright).symm.trans
    (finCongr (sidePorts_length_of_count_one code.right hright))

/-- A right port's new edge name is its position in the physical word. -/
theorem rawCodeRightMajorPermutation_get
    (code : RawCode)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (index : Fin (sidePorts code.right).length) :
    rawCodeRightMajorPermutation code hright
        ((sidePorts code.right).get index) =
      Fin.cast (sidePorts_length_of_count_one code.right hright) index := by
  have hget :
      (List.getEquivOfForallCountEqOne
        (sidePorts code.right) hright) index =
          (sidePorts code.right).get index := rfl
  have h := Equiv.symm_apply_apply
    (List.getEquivOfForallCountEqOne
      (sidePorts code.right) hright) index
  rw [hget] at h
  change Fin.cast (sidePorts_length_of_count_one code.right hright)
      ((List.getEquivOfForallCountEqOne
        (sidePorts code.right) hright).symm
          ((sidePorts code.right).get index)) =
      Fin.cast (sidePorts_length_of_count_one code.right hright) index
  exact congrArg _ h

/-- The renumbered right shore lists the edge names in row-major order. -/
theorem rawCodeRightMajor_rightPorts
    (code : RawCode)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1) :
    (sidePorts (code.renameEdges
      (rawCodeRightMajorPermutation code hright)).right).map Fin.val =
        List.range code.edgeCount := by
  change (sidePorts (code.right.map
    (Row.mapEdges (rawCodeRightMajorPermutation code hright)))).map Fin.val =
      List.range code.edgeCount
  rw [sidePorts_mapEdges]
  apply List.ext_getElem
  · simp [sidePorts_length_of_count_one code.right hright]
  · intro index hleft hrightIndex
    simp only [List.getElem_map, List.getElem_range]
    have hpos : index < (sidePorts code.right).length := by
      simpa only [List.length_map] using hleft
    let pos : Fin (sidePorts code.right).length := ⟨index, hpos⟩
    have h := rawCodeRightMajorPermutation_get code hright pos
    simpa only [pos, Fin.val_cast, List.get_eq_getElem]
      using congrArg Fin.val h

/-- Right-major renaming keeps a supplied plane certificate. -/
theorem rawCodeRightMajor_isPlane
    (code : RawCode)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (hplane : code.IsPlane) :
    (code.renameEdges (rawCodeRightMajorPermutation code hright)).IsPlane :=
  isPlane_renameEdges code (rawCodeRightMajorPermutation code hright) hplane

/-- Edge renaming preserves the one-port-per-edge condition on both shores. -/
theorem rawCodeComplete_renameEdges
    (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (rename : Equiv.Perm (Fin code.edgeCount)) :
    (∀ edge : Fin (code.renameEdges rename).edgeCount,
      (sidePorts (code.renameEdges rename).left).count edge = 1) ∧
    (∀ edge : Fin (code.renameEdges rename).edgeCount,
      (sidePorts (code.renameEdges rename).right).count edge = 1) := by
  constructor
  · intro edge
    change Fin code.edgeCount at edge
    change (sidePorts (code.left.map (Row.mapEdges rename))).count edge = 1
    rw [sidePorts_mapEdges]
    have h := List.count_map_of_injective
      (sidePorts code.left) rename rename.injective
      (rename.symm edge)
    rw [rename.apply_symm_apply] at h
    exact h.trans (hleft (rename.symm edge))
  · intro edge
    change Fin code.edgeCount at edge
    change (sidePorts (code.right.map (Row.mapEdges rename))).count edge = 1
    rw [sidePorts_mapEdges]
    have h := List.count_map_of_injective
      (sidePorts code.right) rename rename.injective
      (rename.symm edge)
    rw [rename.apply_symm_apply] at h
    exact h.trans (hright (rename.symm edge))

end SymPlGH.Bridge
