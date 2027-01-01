module

public import SymPlGH.Paper.Census.ParityCheckSplit
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem harm13_561 : harmMasks (level13.getD 561 ⟨0, []⟩) = [0, 1, 14, 15, 22, 23, 24, 25, 102, 103, 104, 105, 112, 113, 126, 127] := by
  decide +kernel

theorem four13_561_0 : fourFrom (level13.getD 561 ⟨0, []⟩) 0 = true := by
  decide +kernel

theorem four13_561_1 : fourFrom (level13.getD 561 ⟨0, []⟩) 1 = true := by
  decide +kernel

theorem four13_561_2 : fourFrom (level13.getD 561 ⟨0, []⟩) 14 = true := by
  decide +kernel

theorem four13_561_3 : fourFrom (level13.getD 561 ⟨0, []⟩) 15 = true := by
  decide +kernel

theorem four13_561_4 : fourFrom (level13.getD 561 ⟨0, []⟩) 22 = true := by
  decide +kernel

theorem four13_561_5 : fourFrom (level13.getD 561 ⟨0, []⟩) 23 = true := by
  decide +kernel

theorem four13_561_6 : fourFrom (level13.getD 561 ⟨0, []⟩) 24 = true := by
  decide +kernel

theorem four13_561_7 : fourFrom (level13.getD 561 ⟨0, []⟩) 25 = true := by
  decide +kernel

theorem four13_561_8 : fourFrom (level13.getD 561 ⟨0, []⟩) 102 = true := by
  decide +kernel

theorem four13_561_9 : fourFrom (level13.getD 561 ⟨0, []⟩) 103 = true := by
  decide +kernel

theorem four13_561_10 : fourFrom (level13.getD 561 ⟨0, []⟩) 104 = true := by
  decide +kernel

theorem four13_561_11 : fourFrom (level13.getD 561 ⟨0, []⟩) 105 = true := by
  decide +kernel

theorem four13_561_12 : fourFrom (level13.getD 561 ⟨0, []⟩) 112 = true := by
  decide +kernel

theorem four13_561_13 : fourFrom (level13.getD 561 ⟨0, []⟩) 113 = true := by
  decide +kernel

theorem four13_561_14 : fourFrom (level13.getD 561 ⟨0, []⟩) 126 = true := by
  decide +kernel

theorem four13_561_15 : fourFrom (level13.getD 561 ⟨0, []⟩) 127 = true := by
  decide +kernel

theorem three13_561 : threeCheck (level13.getD 561 ⟨0, []⟩) = true := by
  decide +kernel

theorem parity13_561 : (fourCheck (level13.getD 561 ⟨0, []⟩) && threeCheck (level13.getD 561 ⟨0, []⟩)) = true := by
  rw [Bool.and_eq_true]
  refine ⟨fourCheck_eq_true_of_fourFrom _ _ harm13_561 fun a ha => ?_, three13_561⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [four13_561_0, four13_561_1, four13_561_2, four13_561_3, four13_561_4, four13_561_5, four13_561_6, four13_561_7, four13_561_8, four13_561_9, four13_561_10, four13_561_11, four13_561_12, four13_561_13, four13_561_14, four13_561_15]

end SymPlGH.Paper.Census
