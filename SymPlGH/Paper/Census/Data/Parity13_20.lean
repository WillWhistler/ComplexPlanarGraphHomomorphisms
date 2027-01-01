module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_868 : (fourCheck (level13.getD 868 ⟨0, []⟩) && threeCheck (level13.getD 868 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_871 : (fourCheck (level13.getD 871 ⟨0, []⟩) && threeCheck (level13.getD 871 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_873 : (fourCheck (level13.getD 873 ⟨0, []⟩) && threeCheck (level13.getD 873 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_874 : (fourCheck (level13.getD 874 ⟨0, []⟩) && threeCheck (level13.getD 874 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_879 : (fourCheck (level13.getD 879 ⟨0, []⟩) && threeCheck (level13.getD 879 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_916 : (fourCheck (level13.getD 916 ⟨0, []⟩) && threeCheck (level13.getD 916 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_920 : (fourCheck (level13.getD 920 ⟨0, []⟩) && threeCheck (level13.getD 920 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_922 : (fourCheck (level13.getD 922 ⟨0, []⟩) && threeCheck (level13.getD 922 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_928 : (fourCheck (level13.getD 928 ⟨0, []⟩) && threeCheck (level13.getD 928 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_934 : (fourCheck (level13.getD 934 ⟨0, []⟩) && threeCheck (level13.getD 934 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
