module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity12_369 : (fourCheck (level12.getD 369 ⟨0, []⟩) && threeCheck (level12.getD 369 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_371 : (fourCheck (level12.getD 371 ⟨0, []⟩) && threeCheck (level12.getD 371 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_380 : (fourCheck (level12.getD 380 ⟨0, []⟩) && threeCheck (level12.getD 380 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_383 : (fourCheck (level12.getD 383 ⟨0, []⟩) && threeCheck (level12.getD 383 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_386 : (fourCheck (level12.getD 386 ⟨0, []⟩) && threeCheck (level12.getD 386 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_388 : (fourCheck (level12.getD 388 ⟨0, []⟩) && threeCheck (level12.getD 388 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_393 : (fourCheck (level12.getD 393 ⟨0, []⟩) && threeCheck (level12.getD 393 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_410 : (fourCheck (level12.getD 410 ⟨0, []⟩) && threeCheck (level12.getD 410 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_411 : (fourCheck (level12.getD 411 ⟨0, []⟩) && threeCheck (level12.getD 411 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_412 : (fourCheck (level12.getD 412 ⟨0, []⟩) && threeCheck (level12.getD 412 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
