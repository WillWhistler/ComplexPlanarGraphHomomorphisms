module

public import SymPlGH.Problem.Planar.PlanarPottsDartExpansionGeometry
public import SymPlGH.Problem.Planar.PlanarPottsDartExpansionSemantics
public import SymPlGH.Problem.Potts.PottsRationalPresentation
public import SymPlGH.Statement.CoefficientChange

/-!
# The fixed rational target of the direct Potts expansion

The map is independent of the source input's degree sequence: every left
row uses trivalent equality and every right row uses one of two binary
signatures. Its exact Holant value is the source proper-colouring count.
-/

@[expose] public section

namespace SymPlGH.Problem.Potts

open SymPlGH.Statement

/-- A source plane map produces a valid plane instance of the single fixed
rational three-state palette. -/
noncomputable def dartExpansionPlaneInput
    (input : PlanarPottsInput) :
    PlaneInput rationalPottsPresentation :=
  ⟨dartExpansionCode input,
    ⟨by
      change (dartExpansionCode input).WellFormed
        (fixedPalette (-1 : ℚ))
      exact dartExpansionCode_wellFormed (-1 : ℚ) input,
      dartExpansionCode_isPlane input⟩⟩

/-- The expansion plane input has the expansion code. -/
@[simp] theorem dartExpansionPlaneInput_code
    (input : PlanarPottsInput) :
    (dartExpansionPlaneInput input).val = dartExpansionCode input := rfl

end SymPlGH.Problem.Potts
