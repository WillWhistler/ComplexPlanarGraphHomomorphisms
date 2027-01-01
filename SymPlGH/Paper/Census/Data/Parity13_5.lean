module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_187 : (fourCheck (level13.getD 187 ⟨0, []⟩) && threeCheck (level13.getD 187 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_200 : (fourCheck (level13.getD 200 ⟨0, []⟩) && threeCheck (level13.getD 200 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_201 : (fourCheck (level13.getD 201 ⟨0, []⟩) && threeCheck (level13.getD 201 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_203 : (fourCheck (level13.getD 203 ⟨0, []⟩) && threeCheck (level13.getD 203 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_205 : (fourCheck (level13.getD 205 ⟨0, []⟩) && threeCheck (level13.getD 205 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_207 : (fourCheck (level13.getD 207 ⟨0, []⟩) && threeCheck (level13.getD 207 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_210 : (fourCheck (level13.getD 210 ⟨0, []⟩) && threeCheck (level13.getD 210 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_240 : (fourCheck (level13.getD 240 ⟨0, []⟩) && threeCheck (level13.getD 240 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_252 : (fourCheck (level13.getD 252 ⟨0, []⟩) && threeCheck (level13.getD 252 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_255 : (fourCheck (level13.getD 255 ⟨0, []⟩) && threeCheck (level13.getD 255 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
