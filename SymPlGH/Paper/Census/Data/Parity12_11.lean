module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity12_336 : (fourCheck (level12.getD 336 ⟨0, []⟩) && threeCheck (level12.getD 336 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_339 : (fourCheck (level12.getD 339 ⟨0, []⟩) && threeCheck (level12.getD 339 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_341 : (fourCheck (level12.getD 341 ⟨0, []⟩) && threeCheck (level12.getD 341 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_344 : (fourCheck (level12.getD 344 ⟨0, []⟩) && threeCheck (level12.getD 344 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_351 : (fourCheck (level12.getD 351 ⟨0, []⟩) && threeCheck (level12.getD 351 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_353 : (fourCheck (level12.getD 353 ⟨0, []⟩) && threeCheck (level12.getD 353 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_354 : (fourCheck (level12.getD 354 ⟨0, []⟩) && threeCheck (level12.getD 354 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_357 : (fourCheck (level12.getD 357 ⟨0, []⟩) && threeCheck (level12.getD 357 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_362 : (fourCheck (level12.getD 362 ⟨0, []⟩) && threeCheck (level12.getD 362 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_367 : (fourCheck (level12.getD 367 ⟨0, []⟩) && threeCheck (level12.getD 367 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
