module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_3843 : (fourCheck (level13.getD 3843 ⟨0, []⟩) && threeCheck (level13.getD 3843 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3844 : (fourCheck (level13.getD 3844 ⟨0, []⟩) && threeCheck (level13.getD 3844 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3847 : (fourCheck (level13.getD 3847 ⟨0, []⟩) && threeCheck (level13.getD 3847 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3852 : (fourCheck (level13.getD 3852 ⟨0, []⟩) && threeCheck (level13.getD 3852 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3855 : (fourCheck (level13.getD 3855 ⟨0, []⟩) && threeCheck (level13.getD 3855 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3859 : (fourCheck (level13.getD 3859 ⟨0, []⟩) && threeCheck (level13.getD 3859 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3860 : (fourCheck (level13.getD 3860 ⟨0, []⟩) && threeCheck (level13.getD 3860 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3863 : (fourCheck (level13.getD 3863 ⟨0, []⟩) && threeCheck (level13.getD 3863 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3864 : (fourCheck (level13.getD 3864 ⟨0, []⟩) && threeCheck (level13.getD 3864 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3865 : (fourCheck (level13.getD 3865 ⟨0, []⟩) && threeCheck (level13.getD 3865 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
