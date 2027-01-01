module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_784 : (fourCheck (level13.getD 784 ⟨0, []⟩) && threeCheck (level13.getD 784 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_790 : (fourCheck (level13.getD 790 ⟨0, []⟩) && threeCheck (level13.getD 790 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_793 : (fourCheck (level13.getD 793 ⟨0, []⟩) && threeCheck (level13.getD 793 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_801 : (fourCheck (level13.getD 801 ⟨0, []⟩) && threeCheck (level13.getD 801 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_802 : (fourCheck (level13.getD 802 ⟨0, []⟩) && threeCheck (level13.getD 802 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_807 : (fourCheck (level13.getD 807 ⟨0, []⟩) && threeCheck (level13.getD 807 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_811 : (fourCheck (level13.getD 811 ⟨0, []⟩) && threeCheck (level13.getD 811 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_825 : (fourCheck (level13.getD 825 ⟨0, []⟩) && threeCheck (level13.getD 825 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_831 : (fourCheck (level13.getD 831 ⟨0, []⟩) && threeCheck (level13.getD 831 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_835 : (fourCheck (level13.getD 835 ⟨0, []⟩) && threeCheck (level13.getD 835 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
