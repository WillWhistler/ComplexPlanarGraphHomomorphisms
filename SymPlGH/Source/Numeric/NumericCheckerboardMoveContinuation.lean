module

public import SymPlGH.Source.Numeric.NumericCheckerboardBigonUpdate
public import SymPlGH.Source.Numeric.NumericCheckerboardLeafCorrect
public import SymPlGH.Source.Numeric.NumericCheckerboardMoveTotal
public import SymPlGH.Source.Numeric.NumericCheckerboardScheduleStep
public import SymPlGH.Source.Map.MapDisjointSumJoin

/-!
# The next numbered checkerboard state

Each of the three physical updates gives the same invariant for
iteration. Either the next rows are empty with root code zero, or
they have a root on a connected plane checkerboard map.
-/

@[expose] public section

namespace SymPlGH.Source.MapCode

open SymPlGH.Algorithm.Pfaffian

noncomputable section

/-- The numeric successor tables of the rotation and the pairing of a map code. -/
abbrev checkerboardMoveRows (code : MapCode) : NumericCheckerboardMap :=
  (numericSuccessorTable code.rotation, numericSuccessorTable code.pairing)

/-- The address continues the checkerboard reduction: either the map is empty and the address is
    zero, or the map is plane and the address selects a legal move. -/
def CheckerboardContinuation (code : MapCode) (address : ℕ) : Prop :=
  (code.dartCount = 0 ∧ address = 0) ∨
    ∃ (plane : code.IsPlane) (root : Fin code.dartCount),
      root.val = address ∧ Nonempty (code.componentPermutationSystem plane.1).CheckerboardColouring

/-- The output is the numbered update to a planar map with four fewer darts obtained by the move. -/
def CheckerboardMoveOutput (before : MapCode) (out : NumericDegreeTwoUpdate) : Prop :=
  ∃ next : MapCode, next.IsPlanar ∧ next.dartCount + 4 = before.dartCount ∧
    out.2.1 = next.checkerboardMoveRows ∧ next.CheckerboardContinuation out.2.2

private theorem CheckerboardContinuation.live {code : MapCode} (planar : code.IsPlanar)
    (one : code.componentCount = 1) (root : Fin code.dartCount)
    (colour : (code.componentPermutationSystem planar.1).CheckerboardColouring) :
    code.CheckerboardContinuation root.val := by
  have nonempty : 0 < code.dartCount := (Nat.zero_le root.val).trans_lt root.isLt
  have connected := code.connected_of_componentCount_eq_one planar.1 one
  have plane := (code.isPlanar_iff_isPlane_of_connected connected nonempty).mp planar
  exact Or.inr ⟨plane, root, rfl, ⟨colour⟩⟩

variable (code : MapCode) (plane : code.IsPlane)

abbrev NumericCheckerboardMoveContinuation.system := code.componentPermutationSystem plane.1
open NumericCheckerboardMoveContinuation

private theorem oneComponent : (system code plane).componentCount = 1 :=
  (code.componentPermutationSystem_componentCount plane.1).trans
    (code.componentCount_eq_one_of_connected plane.2.2.1 plane.2.1)

private theorem planar_system : (system code plane).planarEulerMeasure = 0 :=
  code.componentPermutationSystem_planarEulerMeasure_zero plane.1
    ((code.isPlanar_iff_isPlane_of_connected plane.2.2.1 plane.2.1).mpr plane)

variable (colour : (system code plane).CheckerboardColouring) {root dart : Fin code.dartCount}

include colour

/-- The degree-two update produces a valid move output. -/
theorem numericDegreeTwoUpdate_continuation (move : (system code plane).DegreeTwoMove root dart) :
    code.CheckerboardMoveOutput (numericDegreeTwoUpdateProgram.run
      (code.checkerboardMoveRows, (dart.val, root.val))) := by
  let chosen : (system code plane).DegreeTwoCut := ⟨root, dart, colour, move⟩
  rw [show numericDegreeTwoUpdateProgram.run (code.checkerboardMoveRows, (dart.val, root.val)) =
    (chosen.originalIndices, (chosen.numberedAfter.checkerboardMoveRows, (chosen.number chosen.afterRoot).val))
    from chosen.numericDegreeTwoUpdate_correct]
  have planar := chosen.numberedAfter_isPlanar (code.planar_system plane)
  exact ⟨chosen.numberedAfter, planar, chosen.numberedAfter_dartCount_add_four, rfl,
    CheckerboardContinuation.live planar
      (chosen.numberedAfter_componentCount.trans (code.oneComponent plane))
      (chosen.number chosen.afterRoot) chosen.numberedAfterColouring⟩

/-- The bigon update produces a valid move output. -/
theorem numericBigonUpdate_continuation (move : (system code plane).BigonMove root dart) :
    code.CheckerboardMoveOutput (numericBigonUpdateProgram.run
      (code.checkerboardMoveRows, (dart.val, root.val))) := by
  let chosen := colour.bigonCut move
  rw [show numericBigonUpdateProgram.run (code.checkerboardMoveRows, (dart.val, root.val)) =
    (chosen.originalIndices, (chosen.numberedBigonAfter.checkerboardMoveRows, (chosen.number chosen.afterRoot).val))
    from chosen.numericBigonUpdate_correct]
  have planar := chosen.numberedBigonAfter_isPlanar (code.planar_system plane)
  exact ⟨chosen.numberedBigonAfter, planar, chosen.numberedBigonAfter_dartCount_add_four, rfl,
    CheckerboardContinuation.live planar
      (chosen.numberedBigonAfter_componentCount.trans (code.oneComponent plane))
      (chosen.number chosen.afterRoot) chosen.numberedBigonAfterColouring⟩

/-- At a leaf move, the degree-two update program produces a valid move output. -/
theorem numericLeafUpdate_continuation (move : (system code plane).LeafMove root dart) :
    code.CheckerboardMoveOutput (numericDegreeTwoUpdateProgram.run
      (code.checkerboardMoveRows, (dart.val, root.val))) := by
  let chosen : (system code plane).LeafCut := ⟨colour, root, dart, move⟩
  have p := code.planar_system plane
  have c := code.oneComponent plane
  rw [show numericDegreeTwoUpdateProgram.run (code.checkerboardMoveRows, (dart.val, root.val)) =
    (chosen.originalIndices, (chosen.numberedAfter.checkerboardMoveRows,
      if moved : chosen.afterDisk.left chosen.attachment ≠ chosen.attachment then
        (chosen.number (chosen.afterRoot moved)).val else 0))
    from chosen.numericLeafUpdate_correct p c]
  have planar := chosen.numberedAfter_isPlanar p c
  refine ⟨chosen.numberedAfter, planar, chosen.numberedAfter_dartCount_add_four, rfl, ?_⟩
  dsimp only
  by_cases moved : chosen.afterDisk.left chosen.attachment ≠ chosen.attachment
  · rw [dite_eq_left moved]
    exact CheckerboardContinuation.live planar
      ((chosen.numberedAfter_componentCount p moved).trans c)
      (chosen.number (chosen.afterRoot moved)) chosen.numberedAfterColouring
  · rw [dite_eq_right moved]
    let _ := (chosen.after_terminal_of_fixed p c (not_not.mp moved)).2
    have size := (Fintype.card_congr chosen.number).trans (Fintype.card_fin _)
    have empty : chosen.numberedAfter.dartCount = 0 := size.symm.trans Fintype.card_eq_zero
    exact Or.inl ⟨empty, rfl⟩

/-- A selected move shrinks the rotation by four entries and
retains a rooted plane checkerboard, unless the rows are exhausted. -/
theorem numericCheckerboardLocalCut_continuation (kind : Fin 3)
    (move : (system code plane).EligibleCheckerboardMove root dart kind) :
    code.CheckerboardMoveOutput
      (numericCheckerboardLocalCut code.checkerboardMoveRows root.val (kind, dart.val)) := by
  fin_cases kind
  · have exactCut := code.numericDegreeTwoUpdate_continuation plane colour move
    rw [numericDegreeTwoUpdateProgram_run] at exactCut
    simpa [numericCheckerboardLocalCut] using exactCut
  · have exactCut := code.numericBigonUpdate_continuation plane colour move
    rw [numericBigonUpdateProgram_run, numericDegreeTwoUpdateProgram_run] at exactCut
    simpa [numericCheckerboardLocalCut] using exactCut
  · have exactCut := code.numericLeafUpdate_continuation plane colour move
    rw [numericDegreeTwoUpdateProgram_run] at exactCut
    simpa [numericCheckerboardLocalCut] using exactCut

omit dart in
/-- The actual selector and dispatcher together give a legal next
state on every connected plane checkerboard with a root dart. -/
theorem numericCheckerboardSelectAndCut_continuation :
    ∃ address : NumericCheckerboardMoveAddress,
      numericCheckerboardMoveSelectorProgram.run (code.checkerboardMoveRows, root.val) = some address ∧
        code.CheckerboardMoveOutput (numericCheckerboardLocalCut code.checkerboardMoveRows root.val address) := by
  obtain ⟨kind, dart, bound, selected, eligible⟩ :=
    code.numericCheckerboardMoveSelector_total plane colour root
  exact ⟨(kind, dart), selected, code.numericCheckerboardLocalCut_continuation plane colour kind eligible⟩

end

end SymPlGH.Source.MapCode
