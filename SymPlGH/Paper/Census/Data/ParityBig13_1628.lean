module

public import SymPlGH.Paper.Census.ParityCheckSplit
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem harm13_1628 : harmMasks (level13.getD 1628 ⟨0, []⟩) = [0, 12, 17, 29, 33, 45, 48, 60, 67, 79, 82, 94, 98, 110, 115, 127] := by
  decide +kernel

theorem four13_1628_0 : fourFrom (level13.getD 1628 ⟨0, []⟩) 0 = true := by
  decide +kernel

theorem four13_1628_1 : fourFrom (level13.getD 1628 ⟨0, []⟩) 12 = true := by
  decide +kernel

theorem four13_1628_2 : fourFrom (level13.getD 1628 ⟨0, []⟩) 17 = true := by
  decide +kernel

theorem four13_1628_3 : fourFrom (level13.getD 1628 ⟨0, []⟩) 29 = true := by
  decide +kernel

theorem four13_1628_4 : fourFrom (level13.getD 1628 ⟨0, []⟩) 33 = true := by
  decide +kernel

theorem four13_1628_5 : fourFrom (level13.getD 1628 ⟨0, []⟩) 45 = true := by
  decide +kernel

theorem four13_1628_6 : fourFrom (level13.getD 1628 ⟨0, []⟩) 48 = true := by
  decide +kernel

theorem four13_1628_7 : fourFrom (level13.getD 1628 ⟨0, []⟩) 60 = true := by
  decide +kernel

theorem four13_1628_8 : fourFrom (level13.getD 1628 ⟨0, []⟩) 67 = true := by
  decide +kernel

theorem four13_1628_9 : fourFrom (level13.getD 1628 ⟨0, []⟩) 79 = true := by
  decide +kernel

theorem four13_1628_10 : fourFrom (level13.getD 1628 ⟨0, []⟩) 82 = true := by
  decide +kernel

theorem four13_1628_11 : fourFrom (level13.getD 1628 ⟨0, []⟩) 94 = true := by
  decide +kernel

theorem four13_1628_12 : fourFrom (level13.getD 1628 ⟨0, []⟩) 98 = true := by
  decide +kernel

theorem four13_1628_13 : fourFrom (level13.getD 1628 ⟨0, []⟩) 110 = true := by
  decide +kernel

theorem four13_1628_14 : fourFrom (level13.getD 1628 ⟨0, []⟩) 115 = true := by
  decide +kernel

theorem four13_1628_15 : fourFrom (level13.getD 1628 ⟨0, []⟩) 127 = true := by
  decide +kernel

theorem three13_1628 : threeCheck (level13.getD 1628 ⟨0, []⟩) = true := by
  decide +kernel

theorem parity13_1628 : (fourCheck (level13.getD 1628 ⟨0, []⟩) && threeCheck (level13.getD 1628 ⟨0, []⟩)) = true := by
  rw [Bool.and_eq_true]
  refine ⟨fourCheck_eq_true_of_fourFrom _ _ harm13_1628 fun a ha => ?_, three13_1628⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [four13_1628_0, four13_1628_1, four13_1628_2, four13_1628_3, four13_1628_4, four13_1628_5, four13_1628_6, four13_1628_7, four13_1628_8, four13_1628_9, four13_1628_10, four13_1628_11, four13_1628_12, four13_1628_13, four13_1628_14, four13_1628_15]

end SymPlGH.Paper.Census
