module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_732 : (fourCheck (level13.getD 732 ⟨0, []⟩) && threeCheck (level13.getD 732 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_742 : (fourCheck (level13.getD 742 ⟨0, []⟩) && threeCheck (level13.getD 742 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_749 : (fourCheck (level13.getD 749 ⟨0, []⟩) && threeCheck (level13.getD 749 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_752 : (fourCheck (level13.getD 752 ⟨0, []⟩) && threeCheck (level13.getD 752 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_755 : (fourCheck (level13.getD 755 ⟨0, []⟩) && threeCheck (level13.getD 755 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_770 : (fourCheck (level13.getD 770 ⟨0, []⟩) && threeCheck (level13.getD 770 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_774 : (fourCheck (level13.getD 774 ⟨0, []⟩) && threeCheck (level13.getD 774 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_775 : (fourCheck (level13.getD 775 ⟨0, []⟩) && threeCheck (level13.getD 775 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_782 : (fourCheck (level13.getD 782 ⟨0, []⟩) && threeCheck (level13.getD 782 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_783 : (fourCheck (level13.getD 783 ⟨0, []⟩) && threeCheck (level13.getD 783 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
