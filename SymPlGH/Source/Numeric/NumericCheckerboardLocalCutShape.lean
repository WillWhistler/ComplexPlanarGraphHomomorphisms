module

public import SymPlGH.Source.Numeric.NumericCheckerboardScheduleStep

/-!
# Bounds on a numbered local cut

Every target printed by reindexing is a rank in the retained row.
On arbitrary input this includes the row-length default. Valid rooted
maps have the sharper strict bound proved by the typed update bridges.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Algorithm.Pfaffian

/-- Reading a row whose entries are bounded gives a bounded value. -/
theorem numberedRowRead_le {row : List ℕ} {budget : ℕ}
    (values : ∀ x ∈ row, x ≤ budget) (i : ℕ) : row[i]?.getD 0 ≤ budget := by
  cases read : row[i]? with
  | none => simp
  | some x => exact values x (List.mem_of_getElem? read)

/-- Both compact rows and the continued root are bounded by the new
frame count. Zero is the root sentinel when the count is zero. -/
structure NumericCheckerboardLocalCutShape (cut : NumericDegreeTwoUpdate) : Prop where
  rotationLength : cut.2.1.1.length = cut.1.length
  pairingLength : cut.2.1.2.length = cut.1.length
  rotationBound : ∀ x ∈ cut.2.1.1, x ≤ cut.1.length
  pairingBound : ∀ x ∈ cut.2.1.2, x ≤ cut.1.length
  rootBound : cut.2.2 ≤ cut.1.length

private theorem degree_two_update_shape (map : NumericCheckerboardMap) (dart root : ℕ) :
    NumericCheckerboardLocalCutShape (numericDegreeTwoUpdate map dart root) := by
  unfold numericDegreeTwoUpdate
  refine ⟨List.length_map _, List.length_map _, ?_, ?_, List.idxOf_le_length⟩
  · intro x member
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp member
    exact List.idxOf_le_length
  · intro x member
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp member
    exact List.idxOf_le_length

private theorem dual_update_shape {cut : NumericDegreeTwoUpdate} (shape : NumericCheckerboardLocalCutShape cut) :
    NumericCheckerboardLocalCutShape (cut.1,((numericMapFaceTable cut.2.1,cut.2.1.2),cut.2.2)) := by
  refine ⟨(numericMapFaceTable_length _).trans shape.rotationLength,shape.pairingLength,?_,
    shape.pairingBound,shape.rootBound⟩
  intro x member
  change x ∈ numericMapFaceTable cut.2.1 at member
  rw [numericMapFaceTable,List.mapIdx_eq_ofFn] at member
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp member
  exact numberedRowRead_le shape.rotationBound _

/-- Every local cut of a numeric checkerboard map satisfies `NumericCheckerboardLocalCutShape`. -/
theorem numericCheckerboardLocalCut_shape (map : NumericCheckerboardMap) (root : ℕ)
    (address : NumericCheckerboardMoveAddress) :
    NumericCheckerboardLocalCutShape (numericCheckerboardLocalCut map root address) := by
  unfold numericCheckerboardLocalCut
  split
  · exact dual_update_shape (degree_two_update_shape _ _ _)
  · exact degree_two_update_shape _ _ _

/-- The cut's reverse crosswalk drops just the displayed original
indices of the preceding step, keeping all others in their order. -/
theorem numericCheckerboardLocalCut_origins (map : NumericCheckerboardMap) (root : ℕ)
    (address : NumericCheckerboardMoveAddress) :
    (numericCheckerboardLocalCut map root address).1 =
      dartCrosswalk map.1.length (numericCheckerboardErased map address) := by
  by_cases bigon : address.1 = 1
  · simp only [numericCheckerboardLocalCut,numericCheckerboardErased,numericDegreeTwoUpdate,
      ite_eq_left bigon,numericMapFaceTable_length]
  · simp only [numericCheckerboardLocalCut,numericCheckerboardErased,numericDegreeTwoUpdate,ite_eq_right bigon]

/-- A local cut has at most as many darts as the map. -/
theorem numericCheckerboardLocalCut_count_le (map : NumericCheckerboardMap) (root : ℕ)
    (address : NumericCheckerboardMoveAddress) :
    (numericCheckerboardLocalCut map root address).1.length ≤ map.1.length := by
  rw [numericCheckerboardLocalCut_origins]
  unfold dartCrosswalk
  exact List.length_filter_le _ _ |>.trans_eq List.length_range

end SymPlGH.Source
