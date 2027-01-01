module

public import SymPlGH.Paper.Census.ParityCheckSplit
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem harm13_2421 : harmMasks (level13.getD 2421 ⟨0, []⟩) = [0, 1, 28, 29, 46, 47, 50, 51, 76, 77, 80, 81, 98, 99, 126, 127] := by
  decide +kernel

theorem four13_2421_0 : fourFrom (level13.getD 2421 ⟨0, []⟩) 0 = true := by
  decide +kernel

theorem four13_2421_1 : fourFrom (level13.getD 2421 ⟨0, []⟩) 1 = true := by
  decide +kernel

theorem four13_2421_2 : fourFrom (level13.getD 2421 ⟨0, []⟩) 28 = true := by
  decide +kernel

theorem four13_2421_3 : fourFrom (level13.getD 2421 ⟨0, []⟩) 29 = true := by
  decide +kernel

theorem four13_2421_4 : fourFrom (level13.getD 2421 ⟨0, []⟩) 46 = true := by
  decide +kernel

theorem four13_2421_5 : fourFrom (level13.getD 2421 ⟨0, []⟩) 47 = true := by
  decide +kernel

theorem four13_2421_6 : fourFrom (level13.getD 2421 ⟨0, []⟩) 50 = true := by
  decide +kernel

theorem four13_2421_7 : fourFrom (level13.getD 2421 ⟨0, []⟩) 51 = true := by
  decide +kernel

theorem four13_2421_8 : fourFrom (level13.getD 2421 ⟨0, []⟩) 76 = true := by
  decide +kernel

theorem four13_2421_9 : fourFrom (level13.getD 2421 ⟨0, []⟩) 77 = true := by
  decide +kernel

theorem four13_2421_10 : fourFrom (level13.getD 2421 ⟨0, []⟩) 80 = true := by
  decide +kernel

theorem four13_2421_11 : fourFrom (level13.getD 2421 ⟨0, []⟩) 81 = true := by
  decide +kernel

theorem four13_2421_12 : fourFrom (level13.getD 2421 ⟨0, []⟩) 98 = true := by
  decide +kernel

theorem four13_2421_13 : fourFrom (level13.getD 2421 ⟨0, []⟩) 99 = true := by
  decide +kernel

theorem four13_2421_14 : fourFrom (level13.getD 2421 ⟨0, []⟩) 126 = true := by
  decide +kernel

theorem four13_2421_15 : fourFrom (level13.getD 2421 ⟨0, []⟩) 127 = true := by
  decide +kernel

theorem three13_2421 : threeCheck (level13.getD 2421 ⟨0, []⟩) = true := by
  decide +kernel

theorem parity13_2421 : (fourCheck (level13.getD 2421 ⟨0, []⟩) && threeCheck (level13.getD 2421 ⟨0, []⟩)) = true := by
  rw [Bool.and_eq_true]
  refine ⟨fourCheck_eq_true_of_fourFrom _ _ harm13_2421 fun a ha => ?_, three13_2421⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [four13_2421_0, four13_2421_1, four13_2421_2, four13_2421_3, four13_2421_4, four13_2421_5, four13_2421_6, four13_2421_7, four13_2421_8, four13_2421_9, four13_2421_10, four13_2421_11, four13_2421_12, four13_2421_13, four13_2421_14, four13_2421_15]

end SymPlGH.Paper.Census
