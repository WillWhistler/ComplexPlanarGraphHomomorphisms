module

public import SymPlGH.Paper.Census.ParityCheckSplit
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem harm13_1805 : harmMasks (level13.getD 1805 ⟨0, []⟩) = [0, 1, 24, 25, 42, 43, 50, 51, 76, 77, 84, 85, 102, 103, 126, 127] := by
  decide +kernel

theorem four13_1805_0 : fourFrom (level13.getD 1805 ⟨0, []⟩) 0 = true := by
  decide +kernel

theorem four13_1805_1 : fourFrom (level13.getD 1805 ⟨0, []⟩) 1 = true := by
  decide +kernel

theorem four13_1805_2 : fourFrom (level13.getD 1805 ⟨0, []⟩) 24 = true := by
  decide +kernel

theorem four13_1805_3 : fourFrom (level13.getD 1805 ⟨0, []⟩) 25 = true := by
  decide +kernel

theorem four13_1805_4 : fourFrom (level13.getD 1805 ⟨0, []⟩) 42 = true := by
  decide +kernel

theorem four13_1805_5 : fourFrom (level13.getD 1805 ⟨0, []⟩) 43 = true := by
  decide +kernel

theorem four13_1805_6 : fourFrom (level13.getD 1805 ⟨0, []⟩) 50 = true := by
  decide +kernel

theorem four13_1805_7 : fourFrom (level13.getD 1805 ⟨0, []⟩) 51 = true := by
  decide +kernel

theorem four13_1805_8 : fourFrom (level13.getD 1805 ⟨0, []⟩) 76 = true := by
  decide +kernel

theorem four13_1805_9 : fourFrom (level13.getD 1805 ⟨0, []⟩) 77 = true := by
  decide +kernel

theorem four13_1805_10 : fourFrom (level13.getD 1805 ⟨0, []⟩) 84 = true := by
  decide +kernel

theorem four13_1805_11 : fourFrom (level13.getD 1805 ⟨0, []⟩) 85 = true := by
  decide +kernel

theorem four13_1805_12 : fourFrom (level13.getD 1805 ⟨0, []⟩) 102 = true := by
  decide +kernel

theorem four13_1805_13 : fourFrom (level13.getD 1805 ⟨0, []⟩) 103 = true := by
  decide +kernel

theorem four13_1805_14 : fourFrom (level13.getD 1805 ⟨0, []⟩) 126 = true := by
  decide +kernel

theorem four13_1805_15 : fourFrom (level13.getD 1805 ⟨0, []⟩) 127 = true := by
  decide +kernel

theorem three13_1805 : threeCheck (level13.getD 1805 ⟨0, []⟩) = true := by
  decide +kernel

theorem parity13_1805 : (fourCheck (level13.getD 1805 ⟨0, []⟩) && threeCheck (level13.getD 1805 ⟨0, []⟩)) = true := by
  rw [Bool.and_eq_true]
  refine ⟨fourCheck_eq_true_of_fourFrom _ _ harm13_1805 fun a ha => ?_, three13_1805⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [four13_1805_0, four13_1805_1, four13_1805_2, four13_1805_3, four13_1805_4, four13_1805_5, four13_1805_6, four13_1805_7, four13_1805_8, four13_1805_9, four13_1805_10, four13_1805_11, four13_1805_12, four13_1805_13, four13_1805_14, four13_1805_15]

end SymPlGH.Paper.Census
