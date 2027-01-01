module

public import SymPlGH.Paper.OrderEightFamily.Cases
public import SymPlGH.Paper.OrderEightFamily.CasesCube

/-!
# The representatives of the five classes of the family

The representatives, as words, of the orbits of Section 46.4 that are classes of the family.
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEightFamily

/-- The representative of family class 1 (C_8^{1,0,0,0}). -/
def familyClass1Word : List (ZMod 4) :=
  [0, 0, 0, 0, 1, 1, 2, 2, 0, 0, 2, 2, 1, 1, 0, 0, 0, 2, 3, 2, 0, 2, 2, 3, 0, 2, 2, 3, 2, 0, 3, 2, 1, 1, 0, 2, 0, 0, 0, 2, 1, 1, 2, 0, 0, 0, 2, 0, 2, 0, 2, 3, 0, 2, 3, 2, 2, 0, 3, 2, 2, 0, 2, 3]

/-- The representative of family class 2 (C_8^{1,3,0,0}). -/
def familyClass2Word : List (ZMod 4) :=
  [0, 0, 0, 0, 1, 1, 2, 2, 0, 0, 2, 2, 1, 1, 0, 0, 0, 2, 1, 0, 0, 2, 0, 1, 0, 2, 0, 1, 2, 0, 1, 0, 1, 1, 0, 2, 0, 0, 0, 2, 1, 1, 2, 0, 0, 0, 2, 0, 2, 0, 0, 1, 0, 2, 1, 0, 2, 0, 1, 0, 2, 0, 0, 1]

/-- The representative of family class 3 (C_8^{1,0,0,1}). -/
def familyClass3Word : List (ZMod 4) :=
  [0, 0, 0, 0, 1, 1, 2, 2, 0, 1, 3, 3, 1, 3, 0, 3, 0, 3, 1, 3, 3, 1, 0, 3, 0, 3, 3, 2, 2, 2, 2, 0, 1, 1, 3, 2, 3, 1, 1, 2, 1, 3, 1, 2, 1, 3, 1, 2, 2, 0, 0, 2, 1, 1, 0, 0, 2, 3, 3, 0, 2, 2, 0, 2]

/-- The representative of family class 4 (C_8^{-1,0,0,1}). -/
def familyClass4Word : List (ZMod 4) :=
  [0, 0, 0, 0, 1, 1, 2, 2, 0, 2, 3, 3, 2, 2, 0, 2, 0, 3, 3, 1, 1, 3, 3, 0, 0, 3, 1, 3, 3, 1, 3, 0, 1, 2, 1, 3, 1, 3, 2, 1, 1, 2, 3, 1, 3, 1, 2, 1, 2, 0, 3, 3, 2, 2, 2, 0, 2, 2, 0, 0, 1, 1, 0, 0]

/-- The representative of family class 5 (C_8^{1,1,0,1}). -/
def familyClass5Word : List (ZMod 4) :=
  [0, 0, 1, 1, 2, 2, 2, 2, 0, 2, 0, 0, 0, 2, 3, 3, 1, 0, 3, 1, 0, 1, 1, 3, 1, 0, 1, 3, 0, 1, 3, 1, 2, 0, 0, 0, 2, 0, 3, 3, 2, 2, 1, 1, 0, 0, 2, 2, 2, 3, 1, 3, 3, 2, 1, 3, 2, 3, 3, 1, 3, 2, 3, 1]

end SymPlGH.Paper.OrderEightFamily
