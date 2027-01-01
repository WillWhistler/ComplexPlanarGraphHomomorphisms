module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellStrandProbe
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnedAction
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The chart of the twisted vacuum through the chart on the wire twin (Lemma 15.17)

Lemma 15.17 (the first position map: the inclusion of the vacua into the host letters),
Lemma 15.17 (the chart of the twisted vacuum, `hostChartU`).

The chart of the twisted vacuum is the inclusion of the vacuum letters into the probes, then the realization of the
probes in their wire twin, then the chart of the host letters on the wire twin (`hostChartU_eq_incl_comp`, from
`jHostChartL_eq_incl_comp`). Read at the copied point pair, its leg at a host coordinate `b` is the combination of the
legs of the chart on the wire twin with the coefficients of the inclusion read there:
`X_b = Σ_a G_(t₀)(a | b) Y_a` (`hostChartU_leg_eq`). This is the free-input content of the comparison of the turned
action of the centre with the action of the comparison code by the legs of the chart.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EDagY Notation.AWY Notation.UReal Notation.inclTF
  SymPlGH.Evaluation.Odd.Record.Notation.padInclY Notation.probeLetters Notation.XW Notation.YB Notation.EActY
  Notation.CBaseY Notation.probeInclY_probeRangeY Notation.ιP Notation.HostY


/-- **The chart of the twisted vacuum through the chart on the wire twin**: the inclusion of the vacuum letters into
the probes, the realization of the probes, then the chart of the host letters on the wire twin. -/
theorem hostChartU_eq_incl_comp : hostChartU Y = ((ιP) ≫ (probeInclY)) ≫ Y.jHostChartW :=
  (congrArg ((ιP) ≫ ·) (jHostChartL_eq_incl_comp Y)).trans (Category.assoc _ _ _).symm

/-- The inclusion of the vacuum letters followed by the realization of the probes is actual. -/
theorem vacProbeIncl_actual : ((ιP) ≫ (probeInclY)).hom ∈ (EActY).actual :=
  (EActY).comp_mem (cellHostIncl_actual_Y Y) (probeInclY_actual Y)

/-- **The leg of the chart of the twisted vacuum at the copied point pair**:
`X_b = Σ_a G_(t₀)(a | b) Y_a`, `G` the inclusion of the vacuum letters into the wire twin read at the copied pair. -/
theorem hostChartU_leg_eq (b : Fine.wordTy (YB) ((CBaseY) (HostY).obj)) :
    cellLegRChart Y (hostChartU Y) b =
      ∑ a, pairReadAll Y ((ιP) ≫ (probeInclY)) (cellPairPt S, a) (cellPairPt S, b) •
        cellLegRChart Y Y.jHostChartW a :=
  (cellPtRead Y).chartAt_comp_submatrix ((ιP) ≫ (probeInclY)) Y.jHostChartW (hostChartU_eq_incl_comp Y)
    (vacProbeIncl_actual Y) (jHostChartW_actual Y) (Equiv.refl (Fin q × Unit)) (cellPairPt S)
    (cellWireLetterEquiv Y true).symm b

end RNatCell

end SymPlGH.Evaluation.Odd.Record
