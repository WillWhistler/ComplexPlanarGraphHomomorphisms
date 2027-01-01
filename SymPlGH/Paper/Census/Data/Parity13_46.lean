module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_2020 : (fourCheck (level13.getD 2020 ⟨0, []⟩) && threeCheck (level13.getD 2020 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2024 : (fourCheck (level13.getD 2024 ⟨0, []⟩) && threeCheck (level13.getD 2024 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2032 : (fourCheck (level13.getD 2032 ⟨0, []⟩) && threeCheck (level13.getD 2032 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2033 : (fourCheck (level13.getD 2033 ⟨0, []⟩) && threeCheck (level13.getD 2033 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2035 : (fourCheck (level13.getD 2035 ⟨0, []⟩) && threeCheck (level13.getD 2035 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2040 : (fourCheck (level13.getD 2040 ⟨0, []⟩) && threeCheck (level13.getD 2040 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2051 : (fourCheck (level13.getD 2051 ⟨0, []⟩) && threeCheck (level13.getD 2051 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2057 : (fourCheck (level13.getD 2057 ⟨0, []⟩) && threeCheck (level13.getD 2057 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2059 : (fourCheck (level13.getD 2059 ⟨0, []⟩) && threeCheck (level13.getD 2059 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2068 : (fourCheck (level13.getD 2068 ⟨0, []⟩) && threeCheck (level13.getD 2068 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
