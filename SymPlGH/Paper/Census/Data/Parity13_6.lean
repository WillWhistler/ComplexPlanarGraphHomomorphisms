module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_256 : (fourCheck (level13.getD 256 ⟨0, []⟩) && threeCheck (level13.getD 256 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_258 : (fourCheck (level13.getD 258 ⟨0, []⟩) && threeCheck (level13.getD 258 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_259 : (fourCheck (level13.getD 259 ⟨0, []⟩) && threeCheck (level13.getD 259 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_260 : (fourCheck (level13.getD 260 ⟨0, []⟩) && threeCheck (level13.getD 260 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_269 : (fourCheck (level13.getD 269 ⟨0, []⟩) && threeCheck (level13.getD 269 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_271 : (fourCheck (level13.getD 271 ⟨0, []⟩) && threeCheck (level13.getD 271 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_274 : (fourCheck (level13.getD 274 ⟨0, []⟩) && threeCheck (level13.getD 274 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_277 : (fourCheck (level13.getD 277 ⟨0, []⟩) && threeCheck (level13.getD 277 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_278 : (fourCheck (level13.getD 278 ⟨0, []⟩) && threeCheck (level13.getD 278 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_280 : (fourCheck (level13.getD 280 ⟨0, []⟩) && threeCheck (level13.getD 280 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
