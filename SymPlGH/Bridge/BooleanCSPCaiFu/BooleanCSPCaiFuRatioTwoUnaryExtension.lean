module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualTableauRatioTwoDescent
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuFivePowerActualBinary
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualUnaryPowers
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuOneUnaryHighArityDescent
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuOneUnarySymmetricMixedTerminal
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualTableauScaledDescent
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuSymmetricMixedHardness
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuRightUnarySubstitution
public import SymPlGH.Bridge.Palette.PaletteLabelledOpenBoundary

/-!
# The physical tableau unary in a named one-row extension

The ratio-two tableau produces an actual right unary and a paid
query that removes one normalized copy. Appending that normalized
row also makes the unary a named source symbol. This file lifts the
actual source witnesses through that append while keeping the paid
query to the original palette.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Reduction.Exact

/-- A physical ratio-two terminal remains physical when right rows are
appended. The new replacement query uses the same old unary boundary;
the table and the exact one-query law are preserved. -/
theorem CaiFuPhysicalRatioTwoTerminal.extendRight
    (P : Presentation 2)
    (terminal : CaiFuPhysicalRatioTwoTerminal P)
    (right : List (SymPlGH.Statement.Signature P.K 2)) :
    CaiFuPhysicalRatioTwoTerminal (P.extend [] right) := by
  obtain ⟨unary, scalar, w, _query, hscalar, hwZero, hwOne,
    hwFourth, hratio, htable, _honeQuery⟩ := terminal
  let Q := P.extend [] right
  let lifted := unary.extend [] right
  have htableLifted : ∀ state : Fin 2,
      lifted.sourceValue ![state] =
        scalar * (if state = 0 then 1 else w) := by
    intro state
    exact htable state
  let query := caiFuScaledRightUnaryStructuredFiniteQuery
    Q lifted scalar w hscalar htableLifted
  refine ⟨lifted, scalar, w, query, hscalar, hwZero,
    hwOne, hwFourth, hratio, htableLifted, ?_⟩
  intro input
  exact caiFuScaledRightUnaryStructuredFiniteQuery_oneQuery
    Q lifted scalar w hscalar htableLifted input

end SymPlGH.Bridge
