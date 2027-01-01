module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity12_178 : (fourCheck (level12.getD 178 ⟨0, []⟩) && threeCheck (level12.getD 178 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_180 : (fourCheck (level12.getD 180 ⟨0, []⟩) && threeCheck (level12.getD 180 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_181 : (fourCheck (level12.getD 181 ⟨0, []⟩) && threeCheck (level12.getD 181 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_183 : (fourCheck (level12.getD 183 ⟨0, []⟩) && threeCheck (level12.getD 183 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_185 : (fourCheck (level12.getD 185 ⟨0, []⟩) && threeCheck (level12.getD 185 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_186 : (fourCheck (level12.getD 186 ⟨0, []⟩) && threeCheck (level12.getD 186 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_188 : (fourCheck (level12.getD 188 ⟨0, []⟩) && threeCheck (level12.getD 188 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_190 : (fourCheck (level12.getD 190 ⟨0, []⟩) && threeCheck (level12.getD 190 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_199 : (fourCheck (level12.getD 199 ⟨0, []⟩) && threeCheck (level12.getD 199 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_204 : (fourCheck (level12.getD 204 ⟨0, []⟩) && threeCheck (level12.getD 204 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
