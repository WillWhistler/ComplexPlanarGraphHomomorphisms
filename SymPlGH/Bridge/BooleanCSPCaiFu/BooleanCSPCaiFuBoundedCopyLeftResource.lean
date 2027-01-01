module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuSymmetricTernaryEncodedHard
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuVirtualEqualityPublicHard
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBoundedCopyTernaryResources

/-!
# Left copy rows in the bounded-copy tableau palette

The degree-four bounded-copy palette already lists left EQ₁, EQ₂ and
EQ₃. Appending any fixed right symbols leaves those rows unchanged.
The fixed-language left resource for its entire right list is therefore
literal and needs no hypothesis.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem.CSP

def copyOneOfSameLeft
    {K : Type} [Field K] (source target : Palette K 2)
    (hleft : source.left = target.left)
    (copy : CaiFuNamedLeftCopyOne source) :
    CaiFuNamedLeftCopyOne target := by
  cases source with | mk left right =>
  cases target with | mk otherRight otherLeft =>
    dsimp at hleft
    cases hleft
    exact ⟨copy.label, copy.arityEq, copy.table⟩

def copyTwoOfSameLeft
    {K : Type} [Field K] (source target : Palette K 2)
    (hleft : source.left = target.left)
    (copy : CaiFuNamedLeftCopyTwo source) :
    CaiFuNamedLeftCopyTwo target := by
  cases source with | mk left right =>
  cases target with | mk otherRight otherLeft =>
    dsimp at hleft
    cases hleft
    exact ⟨copy.label, copy.arityEq, copy.table⟩

def copyThreeOfSameLeft
    {K : Type} [Field K] (source target : Palette K 2)
    (hleft : source.left = target.left)
    (copy : CaiFuTernaryCopyResource source) :
    CaiFuTernaryCopyResource target := by
  cases source with | mk left right =>
  cases target with | mk otherRight otherLeft =>
    dsimp at hleft
    cases hleft
    exact ⟨copy.label, copy.arityEq, copy.table⟩

/-- All left copy and right row selections are canonical in a bounded
copy palette, even after appending extra right signatures. -/
noncomputable def caiFuBoundedCopyExtendedLeftResource
    (P : Presentation 2)
    (extra : List (Statement.Signature P.K 2)) :
    BooleanCSPFixedLanguageLeftResource
      (languageOfList
        ((P.withPalette
          (caiFuBoundedCopyPalette P.palette.right 4)).extend [] extra).palette.right)
      ((P.withPalette
        (caiFuBoundedCopyPalette P.palette.right 4)).extend [] extra).palette where
  copyOne := copyOneOfSameLeft
    (caiFuBoundedCopyPalette P.palette.right 4) _
    (by simp [Presentation.extend, Presentation.withPalette,
      Palette.extend]) (caiFuBoundedCopyNamedOne P)
  copyTwo := copyTwoOfSameLeft
    (caiFuBoundedCopyPalette P.palette.right 4) _
    (by simp [Presentation.extend, Presentation.withPalette,
      Palette.extend]) (caiFuBoundedCopyNamedTwo P)
  copyThree := copyThreeOfSameLeft
    (caiFuBoundedCopyPalette P.palette.right 4) _
    (by simp [Presentation.extend, Presentation.withPalette,
      Palette.extend])
    (caiFuBoundedCopyTernaryResource
      P.palette.right 4 (by decide))
  constraintLabel label := label
  constraintArity _ := rfl
  constraintTable _ _ := rfl

end SymPlGH.Bridge
