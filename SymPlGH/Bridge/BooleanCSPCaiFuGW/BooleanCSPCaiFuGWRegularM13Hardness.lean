module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWExceptionalIncidenceHardness
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWFourStarterSpectrum
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWRecursiveRightStarterLabelProgram
public import SymPlGH.Diagram.OrderedGadgetCorollaCoordinateMachine

/-!
# Paid regular degree-four hardness from the (M_{1,3}) starter

The ordered starter uses the literal generator and capped transfer
word. The F₃M₂^j finishers provide the diagonal interpolation and
Figure 4.2 supplies the fixed-degree vertex-cover reduction.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem SymPlGH.Problem.CSP
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Diagram SymPlGH.Diagram.OrderedGadget
open scoped Matrix

noncomputable section

variable (P : Presentation 2) (a b : P.K)

/-- The degree-four recursive transfer boundary uses only allowed labels. -/
theorem guoWilliamsFourRecursiveTransferBoundary_usesLabels
    {allowed : Bool × ℕ → Prop} (eqFour : allowed (false, 4)) (gen : allowed (true, 0)) :
    (guoWilliamsFourRecursiveTransferBoundary a b).UsesLabels allowed := by
  let generator := guoWilliamsF2GeneratorBoundary_usesLabels a b gen
  have f2 := guoWilliamsF2DegreeFourActualBoundary_usesLabels a b eqFour gen
  have factor : (guoWilliamsRecursiveBFour a b).UsesLabels allowed := by
    unfold guoWilliamsRecursiveBFour guoWilliamsRecursiveBFourRaw
    apply PaletteFormalBoundary.usesLabels_relabelColour
    apply PaletteFormalBoundary.usesLabels_closeAdjacentCanonical
    exact PaletteFormalBoundary.usesLabels_attachTwoPortAtFirst f2 generator (by decide)
  unfold guoWilliamsFourRecursiveTransferBoundary
  exact PaletteFormalBoundary.usesLabels_relabelColour _
    (PaletteFormalBoundary.usesLabels_attachTwoPortAtFirst factor generator (by decide))

end

end SymPlGH.Bridge
