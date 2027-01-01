module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_1921 : (fourCheck (level13.getD 1921 ⟨0, []⟩) && threeCheck (level13.getD 1921 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1922 : (fourCheck (level13.getD 1922 ⟨0, []⟩) && threeCheck (level13.getD 1922 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1927 : (fourCheck (level13.getD 1927 ⟨0, []⟩) && threeCheck (level13.getD 1927 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1936 : (fourCheck (level13.getD 1936 ⟨0, []⟩) && threeCheck (level13.getD 1936 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1938 : (fourCheck (level13.getD 1938 ⟨0, []⟩) && threeCheck (level13.getD 1938 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1941 : (fourCheck (level13.getD 1941 ⟨0, []⟩) && threeCheck (level13.getD 1941 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1948 : (fourCheck (level13.getD 1948 ⟨0, []⟩) && threeCheck (level13.getD 1948 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1952 : (fourCheck (level13.getD 1952 ⟨0, []⟩) && threeCheck (level13.getD 1952 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1956 : (fourCheck (level13.getD 1956 ⟨0, []⟩) && threeCheck (level13.getD 1956 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1962 : (fourCheck (level13.getD 1962 ⟨0, []⟩) && threeCheck (level13.getD 1962 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
