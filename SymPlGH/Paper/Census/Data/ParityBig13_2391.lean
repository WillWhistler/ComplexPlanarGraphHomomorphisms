module

public import SymPlGH.Paper.Census.ParityCheckSplit
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem harm13_2391 : harmMasks (level13.getD 2391 ⟨0, []⟩) = [0, 1, 28, 29, 44, 45, 48, 49, 78, 79, 82, 83, 98, 99, 126, 127] := by
  decide +kernel

theorem four13_2391_0 : fourFrom (level13.getD 2391 ⟨0, []⟩) 0 = true := by
  decide +kernel

theorem four13_2391_1 : fourFrom (level13.getD 2391 ⟨0, []⟩) 1 = true := by
  decide +kernel

theorem four13_2391_2 : fourFrom (level13.getD 2391 ⟨0, []⟩) 28 = true := by
  decide +kernel

theorem four13_2391_3 : fourFrom (level13.getD 2391 ⟨0, []⟩) 29 = true := by
  decide +kernel

theorem four13_2391_4 : fourFrom (level13.getD 2391 ⟨0, []⟩) 44 = true := by
  decide +kernel

theorem four13_2391_5 : fourFrom (level13.getD 2391 ⟨0, []⟩) 45 = true := by
  decide +kernel

theorem four13_2391_6 : fourFrom (level13.getD 2391 ⟨0, []⟩) 48 = true := by
  decide +kernel

theorem four13_2391_7 : fourFrom (level13.getD 2391 ⟨0, []⟩) 49 = true := by
  decide +kernel

theorem four13_2391_8 : fourFrom (level13.getD 2391 ⟨0, []⟩) 78 = true := by
  decide +kernel

theorem four13_2391_9 : fourFrom (level13.getD 2391 ⟨0, []⟩) 79 = true := by
  decide +kernel

theorem four13_2391_10 : fourFrom (level13.getD 2391 ⟨0, []⟩) 82 = true := by
  decide +kernel

theorem four13_2391_11 : fourFrom (level13.getD 2391 ⟨0, []⟩) 83 = true := by
  decide +kernel

theorem four13_2391_12 : fourFrom (level13.getD 2391 ⟨0, []⟩) 98 = true := by
  decide +kernel

theorem four13_2391_13 : fourFrom (level13.getD 2391 ⟨0, []⟩) 99 = true := by
  decide +kernel

theorem four13_2391_14 : fourFrom (level13.getD 2391 ⟨0, []⟩) 126 = true := by
  decide +kernel

theorem four13_2391_15 : fourFrom (level13.getD 2391 ⟨0, []⟩) 127 = true := by
  decide +kernel

theorem three13_2391 : threeCheck (level13.getD 2391 ⟨0, []⟩) = true := by
  decide +kernel

theorem parity13_2391 : (fourCheck (level13.getD 2391 ⟨0, []⟩) && threeCheck (level13.getD 2391 ⟨0, []⟩)) = true := by
  rw [Bool.and_eq_true]
  refine ⟨fourCheck_eq_true_of_fourFrom _ _ harm13_2391 fun a ha => ?_, three13_2391⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [four13_2391_0, four13_2391_1, four13_2391_2, four13_2391_3, four13_2391_4, four13_2391_5, four13_2391_6, four13_2391_7, four13_2391_8, four13_2391_9, four13_2391_10, four13_2391_11, four13_2391_12, four13_2391_13, four13_2391_14, four13_2391_15]

end SymPlGH.Paper.Census
