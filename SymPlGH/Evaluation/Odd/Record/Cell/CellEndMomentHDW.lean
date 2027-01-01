module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellEndWireCorner
public import SymPlGH.Evaluation.Odd.Record.Cell.CellEndMomentEndW
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJEndCutPassAt
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The compressed trace of the end cut on the wire twin as the trace of the carrier end cut

See Lemma 15.17.

The compressed trace `tr (U₀ᴴ D_W U₀)` of the end cut on the wire twin is the trace at the copied point pair of the
corner of the end cut on the fine host letter (`endCut_wire_trace`); once that equals the trace of the carrier end cut
of `Y.jFineCut` at `jEndScale` read under `e`, this is the premise `hDW` of `cellsJ_endMoment_trace` (`cellsJ_hDW`).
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

namespace RNatCell

attribute [local instance] StrandComponent.positionGroup

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.AlphY Notation.ExtCY_2 Notation.CBaseY Notation.EActY Notation.CRY
  Notation.CRc Notation.EDagY Notation.AWY Notation.PosEY Notation.UReal Notation.inclTF Notation.probeLetters
  Notation.XW Notation.JCY Notation.CrossEY Notation.MuCY Notation.cSY Notation.FPY Notation.SplRY_SplLY
  Notation.GY_rY_etc Notation.PJY Notation.FMulY Notation.T0Y Notation.F'Y Notation.tauY_cpLY_etc
  Notation.probeInclY_probeRangeY Notation.EndCY

/-- **The premise `hDW` of the total moment** from the trace at the copied point pair of the corner of the end cut. -/
theorem cellsJ_hDW {Lc : Type} [Fintype Lc] (e : Lc ≃ Y.jFineCut.cHost.Y)
    (h4 : ∑ g, (CRc) (fineCornerY Y ≫ (EndCY) ≫ (EDagY).adjoint (fineCornerY Y)) (T0Y, g) (T0Y, g) =
      (Matrix.of fun g y => PassedCarrier.mat (Y.jFineCut.cEndCutPass Y.jEndScale) (e g) (e y)).trace) :
    ((fineChartRd Y)ᴴ * Y.wireEndMat ((AWY).adjoint Y.probeRealW ≫
        (InducedCategory.homMk (EndCY) : Y.probeWord ⟶ Y.probeWord) ≫ Y.probeRealW) * fineChartRd Y).trace =
      (Matrix.of fun g y => PassedCarrier.mat (Y.jFineCut.cEndCutPass Y.jEndScale) (e g) (e y)).trace :=
  (endCut_wire_trace Y).trans h4

end RNatCell

end SymPlGH.Evaluation.Odd.Record
