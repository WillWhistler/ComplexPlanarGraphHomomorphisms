module

public import SymPlGH.Paper.Census.ParityCheckSplit
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem harm13_1777 : harmMasks (level13.getD 1777 ⟨0, []⟩) = [0, 14, 22, 24, 32, 46, 54, 56, 71, 73, 81, 95, 103, 105, 113, 127] := by
  decide +kernel

theorem four13_1777_0 : fourFrom (level13.getD 1777 ⟨0, []⟩) 0 = true := by
  decide +kernel

theorem four13_1777_1 : fourFrom (level13.getD 1777 ⟨0, []⟩) 14 = true := by
  decide +kernel

theorem four13_1777_2 : fourFrom (level13.getD 1777 ⟨0, []⟩) 22 = true := by
  decide +kernel

theorem four13_1777_3 : fourFrom (level13.getD 1777 ⟨0, []⟩) 24 = true := by
  decide +kernel

theorem four13_1777_4 : fourFrom (level13.getD 1777 ⟨0, []⟩) 32 = true := by
  decide +kernel

theorem four13_1777_5 : fourFrom (level13.getD 1777 ⟨0, []⟩) 46 = true := by
  decide +kernel

theorem four13_1777_6 : fourFrom (level13.getD 1777 ⟨0, []⟩) 54 = true := by
  decide +kernel

theorem four13_1777_7 : fourFrom (level13.getD 1777 ⟨0, []⟩) 56 = true := by
  decide +kernel

theorem four13_1777_8 : fourFrom (level13.getD 1777 ⟨0, []⟩) 71 = true := by
  decide +kernel

theorem four13_1777_9 : fourFrom (level13.getD 1777 ⟨0, []⟩) 73 = true := by
  decide +kernel

theorem four13_1777_10 : fourFrom (level13.getD 1777 ⟨0, []⟩) 81 = true := by
  decide +kernel

theorem four13_1777_11 : fourFrom (level13.getD 1777 ⟨0, []⟩) 95 = true := by
  decide +kernel

theorem four13_1777_12 : fourFrom (level13.getD 1777 ⟨0, []⟩) 103 = true := by
  decide +kernel

theorem four13_1777_13 : fourFrom (level13.getD 1777 ⟨0, []⟩) 105 = true := by
  decide +kernel

theorem four13_1777_14 : fourFrom (level13.getD 1777 ⟨0, []⟩) 113 = true := by
  decide +kernel

theorem four13_1777_15 : fourFrom (level13.getD 1777 ⟨0, []⟩) 127 = true := by
  decide +kernel

theorem three13_1777 : threeCheck (level13.getD 1777 ⟨0, []⟩) = true := by
  decide +kernel

theorem parity13_1777 : (fourCheck (level13.getD 1777 ⟨0, []⟩) && threeCheck (level13.getD 1777 ⟨0, []⟩)) = true := by
  rw [Bool.and_eq_true]
  refine ⟨fourCheck_eq_true_of_fourFrom _ _ harm13_1777 fun a ha => ?_, three13_1777⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [four13_1777_0, four13_1777_1, four13_1777_2, four13_1777_3, four13_1777_4, four13_1777_5, four13_1777_6, four13_1777_7, four13_1777_8, four13_1777_9, four13_1777_10, four13_1777_11, four13_1777_12, four13_1777_13, four13_1777_14, four13_1777_15]

end SymPlGH.Paper.Census
