module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.ParityBig12_219
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity12_212 : (fourCheck (level12.getD 212 ⟨0, []⟩) && threeCheck (level12.getD 212 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_213 : (fourCheck (level12.getD 213 ⟨0, []⟩) && threeCheck (level12.getD 213 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_216 : (fourCheck (level12.getD 216 ⟨0, []⟩) && threeCheck (level12.getD 216 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_222 : (fourCheck (level12.getD 222 ⟨0, []⟩) && threeCheck (level12.getD 222 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_227 : (fourCheck (level12.getD 227 ⟨0, []⟩) && threeCheck (level12.getD 227 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_236 : (fourCheck (level12.getD 236 ⟨0, []⟩) && threeCheck (level12.getD 236 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_237 : (fourCheck (level12.getD 237 ⟨0, []⟩) && threeCheck (level12.getD 237 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_238 : (fourCheck (level12.getD 238 ⟨0, []⟩) && threeCheck (level12.getD 238 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_243 : (fourCheck (level12.getD 243 ⟨0, []⟩) && threeCheck (level12.getD 243 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
