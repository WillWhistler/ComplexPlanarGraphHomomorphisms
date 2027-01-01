module

public import SymPlGH.Paper.Census.ParityCheckSplit
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem harm13_674 : harmMasks (level13.getD 674 ⟨0, []⟩) = [0, 15, 22, 25, 38, 41, 48, 63, 64, 79, 86, 89, 102, 105, 112, 127] := by
  decide +kernel

theorem four13_674_0 : fourFrom (level13.getD 674 ⟨0, []⟩) 0 = true := by
  decide +kernel

theorem four13_674_1 : fourFrom (level13.getD 674 ⟨0, []⟩) 15 = true := by
  decide +kernel

theorem four13_674_2 : fourFrom (level13.getD 674 ⟨0, []⟩) 22 = true := by
  decide +kernel

theorem four13_674_3 : fourFrom (level13.getD 674 ⟨0, []⟩) 25 = true := by
  decide +kernel

theorem four13_674_4 : fourFrom (level13.getD 674 ⟨0, []⟩) 38 = true := by
  decide +kernel

theorem four13_674_5 : fourFrom (level13.getD 674 ⟨0, []⟩) 41 = true := by
  decide +kernel

theorem four13_674_6 : fourFrom (level13.getD 674 ⟨0, []⟩) 48 = true := by
  decide +kernel

theorem four13_674_7 : fourFrom (level13.getD 674 ⟨0, []⟩) 63 = true := by
  decide +kernel

theorem four13_674_8 : fourFrom (level13.getD 674 ⟨0, []⟩) 64 = true := by
  decide +kernel

theorem four13_674_9 : fourFrom (level13.getD 674 ⟨0, []⟩) 79 = true := by
  decide +kernel

theorem four13_674_10 : fourFrom (level13.getD 674 ⟨0, []⟩) 86 = true := by
  decide +kernel

theorem four13_674_11 : fourFrom (level13.getD 674 ⟨0, []⟩) 89 = true := by
  decide +kernel

theorem four13_674_12 : fourFrom (level13.getD 674 ⟨0, []⟩) 102 = true := by
  decide +kernel

theorem four13_674_13 : fourFrom (level13.getD 674 ⟨0, []⟩) 105 = true := by
  decide +kernel

theorem four13_674_14 : fourFrom (level13.getD 674 ⟨0, []⟩) 112 = true := by
  decide +kernel

theorem four13_674_15 : fourFrom (level13.getD 674 ⟨0, []⟩) 127 = true := by
  decide +kernel

theorem three13_674 : threeCheck (level13.getD 674 ⟨0, []⟩) = true := by
  decide +kernel

theorem parity13_674 : (fourCheck (level13.getD 674 ⟨0, []⟩) && threeCheck (level13.getD 674 ⟨0, []⟩)) = true := by
  rw [Bool.and_eq_true]
  refine ⟨fourCheck_eq_true_of_fourFrom _ _ harm13_674 fun a ha => ?_, three13_674⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [four13_674_0, four13_674_1, four13_674_2, four13_674_3, four13_674_4, four13_674_5, four13_674_6, four13_674_7, four13_674_8, four13_674_9, four13_674_10, four13_674_11, four13_674_12, four13_674_13, four13_674_14, four13_674_15]

end SymPlGH.Paper.Census
