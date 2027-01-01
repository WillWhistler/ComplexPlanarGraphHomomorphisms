module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_936 : (fourCheck (level13.getD 936 ⟨0, []⟩) && threeCheck (level13.getD 936 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_959 : (fourCheck (level13.getD 959 ⟨0, []⟩) && threeCheck (level13.getD 959 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_960 : (fourCheck (level13.getD 960 ⟨0, []⟩) && threeCheck (level13.getD 960 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_961 : (fourCheck (level13.getD 961 ⟨0, []⟩) && threeCheck (level13.getD 961 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_962 : (fourCheck (level13.getD 962 ⟨0, []⟩) && threeCheck (level13.getD 962 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_963 : (fourCheck (level13.getD 963 ⟨0, []⟩) && threeCheck (level13.getD 963 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_965 : (fourCheck (level13.getD 965 ⟨0, []⟩) && threeCheck (level13.getD 965 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_967 : (fourCheck (level13.getD 967 ⟨0, []⟩) && threeCheck (level13.getD 967 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_968 : (fourCheck (level13.getD 968 ⟨0, []⟩) && threeCheck (level13.getD 968 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_974 : (fourCheck (level13.getD 974 ⟨0, []⟩) && threeCheck (level13.getD 974 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
