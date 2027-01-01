module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_2944 : (fourCheck (level13.getD 2944 ⟨0, []⟩) && threeCheck (level13.getD 2944 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2947 : (fourCheck (level13.getD 2947 ⟨0, []⟩) && threeCheck (level13.getD 2947 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2950 : (fourCheck (level13.getD 2950 ⟨0, []⟩) && threeCheck (level13.getD 2950 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2956 : (fourCheck (level13.getD 2956 ⟨0, []⟩) && threeCheck (level13.getD 2956 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2958 : (fourCheck (level13.getD 2958 ⟨0, []⟩) && threeCheck (level13.getD 2958 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2959 : (fourCheck (level13.getD 2959 ⟨0, []⟩) && threeCheck (level13.getD 2959 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2961 : (fourCheck (level13.getD 2961 ⟨0, []⟩) && threeCheck (level13.getD 2961 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2963 : (fourCheck (level13.getD 2963 ⟨0, []⟩) && threeCheck (level13.getD 2963 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2966 : (fourCheck (level13.getD 2966 ⟨0, []⟩) && threeCheck (level13.getD 2966 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2968 : (fourCheck (level13.getD 2968 ⟨0, []⟩) && threeCheck (level13.getD 2968 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
