module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_3923 : (fourCheck (level13.getD 3923 ⟨0, []⟩) && threeCheck (level13.getD 3923 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3924 : (fourCheck (level13.getD 3924 ⟨0, []⟩) && threeCheck (level13.getD 3924 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3930 : (fourCheck (level13.getD 3930 ⟨0, []⟩) && threeCheck (level13.getD 3930 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3939 : (fourCheck (level13.getD 3939 ⟨0, []⟩) && threeCheck (level13.getD 3939 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3941 : (fourCheck (level13.getD 3941 ⟨0, []⟩) && threeCheck (level13.getD 3941 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3942 : (fourCheck (level13.getD 3942 ⟨0, []⟩) && threeCheck (level13.getD 3942 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3943 : (fourCheck (level13.getD 3943 ⟨0, []⟩) && threeCheck (level13.getD 3943 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3944 : (fourCheck (level13.getD 3944 ⟨0, []⟩) && threeCheck (level13.getD 3944 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3955 : (fourCheck (level13.getD 3955 ⟨0, []⟩) && threeCheck (level13.getD 3955 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3961 : (fourCheck (level13.getD 3961 ⟨0, []⟩) && threeCheck (level13.getD 3961 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
