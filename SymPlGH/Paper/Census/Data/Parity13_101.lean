module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_4263 : (fourCheck (level13.getD 4263 ⟨0, []⟩) && threeCheck (level13.getD 4263 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_4278 : (fourCheck (level13.getD 4278 ⟨0, []⟩) && threeCheck (level13.getD 4278 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_4279 : (fourCheck (level13.getD 4279 ⟨0, []⟩) && threeCheck (level13.getD 4279 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_4281 : (fourCheck (level13.getD 4281 ⟨0, []⟩) && threeCheck (level13.getD 4281 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_4288 : (fourCheck (level13.getD 4288 ⟨0, []⟩) && threeCheck (level13.getD 4288 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_4291 : (fourCheck (level13.getD 4291 ⟨0, []⟩) && threeCheck (level13.getD 4291 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_4292 : (fourCheck (level13.getD 4292 ⟨0, []⟩) && threeCheck (level13.getD 4292 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_4293 : (fourCheck (level13.getD 4293 ⟨0, []⟩) && threeCheck (level13.getD 4293 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_4297 : (fourCheck (level13.getD 4297 ⟨0, []⟩) && threeCheck (level13.getD 4297 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_4302 : (fourCheck (level13.getD 4302 ⟨0, []⟩) && threeCheck (level13.getD 4302 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
