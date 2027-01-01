module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_4136 : (fourCheck (level13.getD 4136 ⟨0, []⟩) && threeCheck (level13.getD 4136 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_4146 : (fourCheck (level13.getD 4146 ⟨0, []⟩) && threeCheck (level13.getD 4146 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_4157 : (fourCheck (level13.getD 4157 ⟨0, []⟩) && threeCheck (level13.getD 4157 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_4158 : (fourCheck (level13.getD 4158 ⟨0, []⟩) && threeCheck (level13.getD 4158 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_4160 : (fourCheck (level13.getD 4160 ⟨0, []⟩) && threeCheck (level13.getD 4160 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_4171 : (fourCheck (level13.getD 4171 ⟨0, []⟩) && threeCheck (level13.getD 4171 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_4172 : (fourCheck (level13.getD 4172 ⟨0, []⟩) && threeCheck (level13.getD 4172 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_4173 : (fourCheck (level13.getD 4173 ⟨0, []⟩) && threeCheck (level13.getD 4173 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_4174 : (fourCheck (level13.getD 4174 ⟨0, []⟩) && threeCheck (level13.getD 4174 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_4175 : (fourCheck (level13.getD 4175 ⟨0, []⟩) && threeCheck (level13.getD 4175 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
