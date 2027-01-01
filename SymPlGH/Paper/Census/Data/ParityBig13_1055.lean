module

public import SymPlGH.Paper.Census.ParityCheckSplit
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem harm13_1055 : harmMasks (level13.getD 1055 ⟨0, []⟩) = [0, 7, 11, 12, 19, 20, 24, 31, 32, 39, 43, 44, 51, 52, 56, 63] := by
  decide +kernel

theorem four13_1055_0 : fourFrom (level13.getD 1055 ⟨0, []⟩) 0 = true := by
  decide +kernel

theorem four13_1055_1 : fourFrom (level13.getD 1055 ⟨0, []⟩) 7 = true := by
  decide +kernel

theorem four13_1055_2 : fourFrom (level13.getD 1055 ⟨0, []⟩) 11 = true := by
  decide +kernel

theorem four13_1055_3 : fourFrom (level13.getD 1055 ⟨0, []⟩) 12 = true := by
  decide +kernel

theorem four13_1055_4 : fourFrom (level13.getD 1055 ⟨0, []⟩) 19 = true := by
  decide +kernel

theorem four13_1055_5 : fourFrom (level13.getD 1055 ⟨0, []⟩) 20 = true := by
  decide +kernel

theorem four13_1055_6 : fourFrom (level13.getD 1055 ⟨0, []⟩) 24 = true := by
  decide +kernel

theorem four13_1055_7 : fourFrom (level13.getD 1055 ⟨0, []⟩) 31 = true := by
  decide +kernel

theorem four13_1055_8 : fourFrom (level13.getD 1055 ⟨0, []⟩) 32 = true := by
  decide +kernel

theorem four13_1055_9 : fourFrom (level13.getD 1055 ⟨0, []⟩) 39 = true := by
  decide +kernel

theorem four13_1055_10 : fourFrom (level13.getD 1055 ⟨0, []⟩) 43 = true := by
  decide +kernel

theorem four13_1055_11 : fourFrom (level13.getD 1055 ⟨0, []⟩) 44 = true := by
  decide +kernel

theorem four13_1055_12 : fourFrom (level13.getD 1055 ⟨0, []⟩) 51 = true := by
  decide +kernel

theorem four13_1055_13 : fourFrom (level13.getD 1055 ⟨0, []⟩) 52 = true := by
  decide +kernel

theorem four13_1055_14 : fourFrom (level13.getD 1055 ⟨0, []⟩) 56 = true := by
  decide +kernel

theorem four13_1055_15 : fourFrom (level13.getD 1055 ⟨0, []⟩) 63 = true := by
  decide +kernel

theorem three13_1055 : threeCheck (level13.getD 1055 ⟨0, []⟩) = true := by
  decide +kernel

theorem parity13_1055 : (fourCheck (level13.getD 1055 ⟨0, []⟩) && threeCheck (level13.getD 1055 ⟨0, []⟩)) = true := by
  rw [Bool.and_eq_true]
  refine ⟨fourCheck_eq_true_of_fourFrom _ _ harm13_1055 fun a ha => ?_, three13_1055⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [four13_1055_0, four13_1055_1, four13_1055_2, four13_1055_3, four13_1055_4, four13_1055_5, four13_1055_6, four13_1055_7, four13_1055_8, four13_1055_9, four13_1055_10, four13_1055_11, four13_1055_12, four13_1055_13, four13_1055_14, four13_1055_15]

end SymPlGH.Paper.Census
