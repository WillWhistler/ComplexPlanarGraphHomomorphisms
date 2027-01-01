module

public import SymPlGH.Paper.Census.ParityCheckSplit
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem harm13_2178 : harmMasks (level13.getD 2178 ⟨0, []⟩) = [0, 11, 19, 24, 35, 40, 48, 59, 68, 79, 87, 92, 103, 108, 116, 127] := by
  decide +kernel

theorem four13_2178_0 : fourFrom (level13.getD 2178 ⟨0, []⟩) 0 = true := by
  decide +kernel

theorem four13_2178_1 : fourFrom (level13.getD 2178 ⟨0, []⟩) 11 = true := by
  decide +kernel

theorem four13_2178_2 : fourFrom (level13.getD 2178 ⟨0, []⟩) 19 = true := by
  decide +kernel

theorem four13_2178_3 : fourFrom (level13.getD 2178 ⟨0, []⟩) 24 = true := by
  decide +kernel

theorem four13_2178_4 : fourFrom (level13.getD 2178 ⟨0, []⟩) 35 = true := by
  decide +kernel

theorem four13_2178_5 : fourFrom (level13.getD 2178 ⟨0, []⟩) 40 = true := by
  decide +kernel

theorem four13_2178_6 : fourFrom (level13.getD 2178 ⟨0, []⟩) 48 = true := by
  decide +kernel

theorem four13_2178_7 : fourFrom (level13.getD 2178 ⟨0, []⟩) 59 = true := by
  decide +kernel

theorem four13_2178_8 : fourFrom (level13.getD 2178 ⟨0, []⟩) 68 = true := by
  decide +kernel

theorem four13_2178_9 : fourFrom (level13.getD 2178 ⟨0, []⟩) 79 = true := by
  decide +kernel

theorem four13_2178_10 : fourFrom (level13.getD 2178 ⟨0, []⟩) 87 = true := by
  decide +kernel

theorem four13_2178_11 : fourFrom (level13.getD 2178 ⟨0, []⟩) 92 = true := by
  decide +kernel

theorem four13_2178_12 : fourFrom (level13.getD 2178 ⟨0, []⟩) 103 = true := by
  decide +kernel

theorem four13_2178_13 : fourFrom (level13.getD 2178 ⟨0, []⟩) 108 = true := by
  decide +kernel

theorem four13_2178_14 : fourFrom (level13.getD 2178 ⟨0, []⟩) 116 = true := by
  decide +kernel

theorem four13_2178_15 : fourFrom (level13.getD 2178 ⟨0, []⟩) 127 = true := by
  decide +kernel

theorem three13_2178 : threeCheck (level13.getD 2178 ⟨0, []⟩) = true := by
  decide +kernel

theorem parity13_2178 : (fourCheck (level13.getD 2178 ⟨0, []⟩) && threeCheck (level13.getD 2178 ⟨0, []⟩)) = true := by
  rw [Bool.and_eq_true]
  refine ⟨fourCheck_eq_true_of_fourFrom _ _ harm13_2178 fun a ha => ?_, three13_2178⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [four13_2178_0, four13_2178_1, four13_2178_2, four13_2178_3, four13_2178_4, four13_2178_5, four13_2178_6, four13_2178_7, four13_2178_8, four13_2178_9, four13_2178_10, four13_2178_11, four13_2178_12, four13_2178_13, four13_2178_14, four13_2178_15]

end SymPlGH.Paper.Census
