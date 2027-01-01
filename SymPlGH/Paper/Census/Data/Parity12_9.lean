module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity12_279 : (fourCheck (level12.getD 279 ⟨0, []⟩) && threeCheck (level12.getD 279 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_282 : (fourCheck (level12.getD 282 ⟨0, []⟩) && threeCheck (level12.getD 282 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_286 : (fourCheck (level12.getD 286 ⟨0, []⟩) && threeCheck (level12.getD 286 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_287 : (fourCheck (level12.getD 287 ⟨0, []⟩) && threeCheck (level12.getD 287 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_291 : (fourCheck (level12.getD 291 ⟨0, []⟩) && threeCheck (level12.getD 291 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_295 : (fourCheck (level12.getD 295 ⟨0, []⟩) && threeCheck (level12.getD 295 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_296 : (fourCheck (level12.getD 296 ⟨0, []⟩) && threeCheck (level12.getD 296 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_304 : (fourCheck (level12.getD 304 ⟨0, []⟩) && threeCheck (level12.getD 304 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_309 : (fourCheck (level12.getD 309 ⟨0, []⟩) && threeCheck (level12.getD 309 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_311 : (fourCheck (level12.getD 311 ⟨0, []⟩) && threeCheck (level12.getD 311 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
