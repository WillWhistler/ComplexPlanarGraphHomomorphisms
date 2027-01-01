module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_1704 : (fourCheck (level13.getD 1704 ⟨0, []⟩) && threeCheck (level13.getD 1704 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1710 : (fourCheck (level13.getD 1710 ⟨0, []⟩) && threeCheck (level13.getD 1710 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1711 : (fourCheck (level13.getD 1711 ⟨0, []⟩) && threeCheck (level13.getD 1711 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1713 : (fourCheck (level13.getD 1713 ⟨0, []⟩) && threeCheck (level13.getD 1713 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1714 : (fourCheck (level13.getD 1714 ⟨0, []⟩) && threeCheck (level13.getD 1714 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1721 : (fourCheck (level13.getD 1721 ⟨0, []⟩) && threeCheck (level13.getD 1721 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1722 : (fourCheck (level13.getD 1722 ⟨0, []⟩) && threeCheck (level13.getD 1722 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1748 : (fourCheck (level13.getD 1748 ⟨0, []⟩) && threeCheck (level13.getD 1748 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1760 : (fourCheck (level13.getD 1760 ⟨0, []⟩) && threeCheck (level13.getD 1760 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1766 : (fourCheck (level13.getD 1766 ⟨0, []⟩) && threeCheck (level13.getD 1766 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
