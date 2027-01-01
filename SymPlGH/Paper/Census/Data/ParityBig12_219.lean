module

public import SymPlGH.Paper.Census.ParityCheckSplit
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem harm12_219 : harmMasks (level12.getD 219 ⟨0, []⟩) = [0, 7, 11, 12, 19, 20, 24, 31, 32, 39, 43, 44, 51, 52, 56, 63] := by
  decide +kernel

theorem four12_219_0 : fourFrom (level12.getD 219 ⟨0, []⟩) 0 = true := by
  decide +kernel

theorem four12_219_1 : fourFrom (level12.getD 219 ⟨0, []⟩) 7 = true := by
  decide +kernel

theorem four12_219_2 : fourFrom (level12.getD 219 ⟨0, []⟩) 11 = true := by
  decide +kernel

theorem four12_219_3 : fourFrom (level12.getD 219 ⟨0, []⟩) 12 = true := by
  decide +kernel

theorem four12_219_4 : fourFrom (level12.getD 219 ⟨0, []⟩) 19 = true := by
  decide +kernel

theorem four12_219_5 : fourFrom (level12.getD 219 ⟨0, []⟩) 20 = true := by
  decide +kernel

theorem four12_219_6 : fourFrom (level12.getD 219 ⟨0, []⟩) 24 = true := by
  decide +kernel

theorem four12_219_7 : fourFrom (level12.getD 219 ⟨0, []⟩) 31 = true := by
  decide +kernel

theorem four12_219_8 : fourFrom (level12.getD 219 ⟨0, []⟩) 32 = true := by
  decide +kernel

theorem four12_219_9 : fourFrom (level12.getD 219 ⟨0, []⟩) 39 = true := by
  decide +kernel

theorem four12_219_10 : fourFrom (level12.getD 219 ⟨0, []⟩) 43 = true := by
  decide +kernel

theorem four12_219_11 : fourFrom (level12.getD 219 ⟨0, []⟩) 44 = true := by
  decide +kernel

theorem four12_219_12 : fourFrom (level12.getD 219 ⟨0, []⟩) 51 = true := by
  decide +kernel

theorem four12_219_13 : fourFrom (level12.getD 219 ⟨0, []⟩) 52 = true := by
  decide +kernel

theorem four12_219_14 : fourFrom (level12.getD 219 ⟨0, []⟩) 56 = true := by
  decide +kernel

theorem four12_219_15 : fourFrom (level12.getD 219 ⟨0, []⟩) 63 = true := by
  decide +kernel

theorem three12_219 : threeCheck (level12.getD 219 ⟨0, []⟩) = true := by
  decide +kernel

theorem parity12_219 : (fourCheck (level12.getD 219 ⟨0, []⟩) && threeCheck (level12.getD 219 ⟨0, []⟩)) = true := by
  rw [Bool.and_eq_true]
  refine ⟨fourCheck_eq_true_of_fourFrom _ _ harm12_219 fun a ha => ?_, three12_219⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [four12_219_0, four12_219_1, four12_219_2, four12_219_3, four12_219_4, four12_219_5, four12_219_6, four12_219_7, four12_219_8, four12_219_9, four12_219_10, four12_219_11, four12_219_12, four12_219_13, four12_219_14, four12_219_15]

end SymPlGH.Paper.Census
