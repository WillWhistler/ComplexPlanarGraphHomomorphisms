module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity12_142 : (fourCheck (level12.getD 142 ⟨0, []⟩) && threeCheck (level12.getD 142 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_148 : (fourCheck (level12.getD 148 ⟨0, []⟩) && threeCheck (level12.getD 148 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_151 : (fourCheck (level12.getD 151 ⟨0, []⟩) && threeCheck (level12.getD 151 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_162 : (fourCheck (level12.getD 162 ⟨0, []⟩) && threeCheck (level12.getD 162 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_163 : (fourCheck (level12.getD 163 ⟨0, []⟩) && threeCheck (level12.getD 163 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_167 : (fourCheck (level12.getD 167 ⟨0, []⟩) && threeCheck (level12.getD 167 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_169 : (fourCheck (level12.getD 169 ⟨0, []⟩) && threeCheck (level12.getD 169 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_170 : (fourCheck (level12.getD 170 ⟨0, []⟩) && threeCheck (level12.getD 170 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_173 : (fourCheck (level12.getD 173 ⟨0, []⟩) && threeCheck (level12.getD 173 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_177 : (fourCheck (level12.getD 177 ⟨0, []⟩) && threeCheck (level12.getD 177 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
