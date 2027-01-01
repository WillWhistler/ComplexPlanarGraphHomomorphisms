module

public import SymPlGH.Diagram.Glue
public import SymPlGH.Diagram.CodeGlue

/-!
# Four-boundary carrier origins for dependent shape codes

Canonical pair glue keeps a numeric `Fin` carrier. The established
survivor equivalence identifies it with original flags avoiding the
two removed boundary flags. This file makes the surviving boundary
flag origin explicit, so two disjoint pair glues can be compared on
their common four-flag survivor carrier.
-/

@[expose] public section

namespace SymPlGH.Diagram.ShapeCode

open SymPlGH.Encoding.FinRemoval

/-- The common old flag carrier retained after two disjoint boundary
pairs are glued in either order. -/
abbrev FourSurvivingFlag
    (code : ShapeCode)
    (first second third fourth : Fin code.boundaryCount) :=
  {flag : Fin code.flag_count //
    (flag ≠ code.boundaryFlag first ∧
      flag ≠ code.boundaryFlag second) ∧
    (flag ≠ code.boundaryFlag third ∧
      flag ≠ code.boundaryFlag fourth)}

/-- Position of an old boundary label after deleting a disjoint pair. -/
def boundaryAfterPair
    (code : ShapeCode)
    (first second third : Fin code.boundaryCount)
    (h12 : first ≠ second) (h13 : first ≠ third)
    (h23 : second ≠ third) : Fin (code.boundaryCount - 2) :=
  removeTwoEquivOfDistinct first second h12
    ⟨third, h13.symm, h23.symm⟩

/-- Reordering the two independent boundary pairs changes only the
grouping of the four flag-survival proofs. -/
def FourSurvivingFlag.swapPairs
    (code : ShapeCode)
    (first second third fourth : Fin code.boundaryCount) :
    FourSurvivingFlag code first second third fourth ≃
      FourSurvivingFlag code third fourth first second where
  toFun flag := ⟨flag.val, ⟨flag.prop.2, flag.prop.1⟩⟩
  invFun flag := ⟨flag.val, ⟨flag.prop.2, flag.prop.1⟩⟩
  left_inv flag := by apply Subtype.ext; rfl
  right_inv flag := by apply Subtype.ext; rfl

end SymPlGH.Diagram.ShapeCode
