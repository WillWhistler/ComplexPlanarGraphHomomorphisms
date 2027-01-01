module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity12_312 : (fourCheck (level12.getD 312 ⟨0, []⟩) && threeCheck (level12.getD 312 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_316 : (fourCheck (level12.getD 316 ⟨0, []⟩) && threeCheck (level12.getD 316 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_317 : (fourCheck (level12.getD 317 ⟨0, []⟩) && threeCheck (level12.getD 317 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_320 : (fourCheck (level12.getD 320 ⟨0, []⟩) && threeCheck (level12.getD 320 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_323 : (fourCheck (level12.getD 323 ⟨0, []⟩) && threeCheck (level12.getD 323 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_326 : (fourCheck (level12.getD 326 ⟨0, []⟩) && threeCheck (level12.getD 326 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_329 : (fourCheck (level12.getD 329 ⟨0, []⟩) && threeCheck (level12.getD 329 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_332 : (fourCheck (level12.getD 332 ⟨0, []⟩) && threeCheck (level12.getD 332 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_333 : (fourCheck (level12.getD 333 ⟨0, []⟩) && threeCheck (level12.getD 333 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_334 : (fourCheck (level12.getD 334 ⟨0, []⟩) && threeCheck (level12.getD 334 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
