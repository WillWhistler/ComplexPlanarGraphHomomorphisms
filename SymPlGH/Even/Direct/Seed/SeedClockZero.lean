module

public import SymPlGH.Even.Direct.LiveMap

/-!
# The live map at the first row of the schedule

Lemmas 14.5 and 14.23: before the first move the
core is the whole input. The live map read at the clock `0` has the darts of the public plane
map of the input, its rotation and pairing, original names equal to the darts, and the computed
checkerboard colours (`liveMapAt_zero_count`, `liveMapAt_zero_rot`, `liveMapAt_zero_pair`,
`liveMapAt_zero_name`, `liveMapAt_zero_black`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.TwoSorted SymPlGH.Record SymPlGH.Algorithm.Pfaffian

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}

/-- The live map at the first row is the live map of the initial schedule. -/
theorem liveMapAt_zero_state (shoreBit : Input D → ℕ → Bool) (x : Input D) :
    liveMapAt shoreBit x 0 = LiveMap.ofSchedule
      (numericCheckerboardScheduleInitial (board D x).checkerboardMoveRows
        ((fieldedEvenCheckerboardSeedProgram D.residuePalette).run x.val.val).val.seed.val.val)
      (originalFaceBit x) (shoreBit x) := rfl

/-- The live map at the first row has the darts of the board. -/
theorem liveMapAt_zero_count (shoreBit : Input D → ℕ → Bool) (x : Input D) :
    (liveMapAt shoreBit x 0).count = (board D x).dartCount := by
  rw [liveMapAt_zero_state]
  simp [LiveMap.ofSchedule,numericCheckerboardScheduleInitial,MapCode.checkerboardMoveRows]

/-- The live map at the first row has the rotation of the board. -/
theorem liveMapAt_zero_rot (shoreBit : Input D → ℕ → Bool) (x : Input D) (d : Fin (board D x).dartCount) :
    (liveMapAt shoreBit x 0).rot d.val = ((board D x).rotation d).val := by
  rw [liveMapAt_zero_state]
  simp [LiveMap.ofSchedule,numericCheckerboardScheduleInitial,MapCode.checkerboardMoveRows,List.getD_eq_getElem?_getD,numericSuccessorTable]

/-- The live map at the first row has the pairing of the board. -/
theorem liveMapAt_zero_pair (shoreBit : Input D → ℕ → Bool) (x : Input D) (d : Fin (board D x).dartCount) :
    (liveMapAt shoreBit x 0).pair d.val = ((board D x).pairing d).val := by
  rw [liveMapAt_zero_state]
  simp [LiveMap.ofSchedule,numericCheckerboardScheduleInitial,MapCode.checkerboardMoveRows,List.getD_eq_getElem?_getD,numericSuccessorTable]

/-- The live map at the first row names each dart by itself. -/
theorem liveMapAt_zero_name (shoreBit : Input D → ℕ → Bool) (x : Input D) (d : ℕ) (hd : d < (board D x).dartCount) :
    (liveMapAt shoreBit x 0).name d = d := by
  rw [liveMapAt_zero_state]
  simp [LiveMap.ofSchedule,numericCheckerboardScheduleInitial,MapCode.checkerboardMoveRows,List.getD_eq_getElem?_getD,hd]

end SymPlGH.Record.Direct
