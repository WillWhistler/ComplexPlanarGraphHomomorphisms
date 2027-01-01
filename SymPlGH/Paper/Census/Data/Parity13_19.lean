module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_836 : (fourCheck (level13.getD 836 ⟨0, []⟩) && threeCheck (level13.getD 836 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_838 : (fourCheck (level13.getD 838 ⟨0, []⟩) && threeCheck (level13.getD 838 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_839 : (fourCheck (level13.getD 839 ⟨0, []⟩) && threeCheck (level13.getD 839 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_843 : (fourCheck (level13.getD 843 ⟨0, []⟩) && threeCheck (level13.getD 843 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_850 : (fourCheck (level13.getD 850 ⟨0, []⟩) && threeCheck (level13.getD 850 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_856 : (fourCheck (level13.getD 856 ⟨0, []⟩) && threeCheck (level13.getD 856 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_858 : (fourCheck (level13.getD 858 ⟨0, []⟩) && threeCheck (level13.getD 858 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_861 : (fourCheck (level13.getD 861 ⟨0, []⟩) && threeCheck (level13.getD 861 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_866 : (fourCheck (level13.getD 866 ⟨0, []⟩) && threeCheck (level13.getD 866 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_867 : (fourCheck (level13.getD 867 ⟨0, []⟩) && threeCheck (level13.getD 867 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
