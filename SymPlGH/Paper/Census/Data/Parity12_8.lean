module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity12_245 : (fourCheck (level12.getD 245 ⟨0, []⟩) && threeCheck (level12.getD 245 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_249 : (fourCheck (level12.getD 249 ⟨0, []⟩) && threeCheck (level12.getD 249 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_251 : (fourCheck (level12.getD 251 ⟨0, []⟩) && threeCheck (level12.getD 251 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_252 : (fourCheck (level12.getD 252 ⟨0, []⟩) && threeCheck (level12.getD 252 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_253 : (fourCheck (level12.getD 253 ⟨0, []⟩) && threeCheck (level12.getD 253 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_254 : (fourCheck (level12.getD 254 ⟨0, []⟩) && threeCheck (level12.getD 254 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_269 : (fourCheck (level12.getD 269 ⟨0, []⟩) && threeCheck (level12.getD 269 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_270 : (fourCheck (level12.getD 270 ⟨0, []⟩) && threeCheck (level12.getD 270 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_271 : (fourCheck (level12.getD 271 ⟨0, []⟩) && threeCheck (level12.getD 271 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_273 : (fourCheck (level12.getD 273 ⟨0, []⟩) && threeCheck (level12.getD 273 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
