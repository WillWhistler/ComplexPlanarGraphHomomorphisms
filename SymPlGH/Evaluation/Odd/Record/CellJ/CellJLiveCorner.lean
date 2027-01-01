module

public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinActCarries
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLegRMul
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJChartWCut
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsActDef
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLegsChart
public import SymPlGH.Evaluation.Odd.Record.CompJPointInputsOn
public import SymPlGH.Evaluation.Odd.Codes.PlaceKroneckerFaithful
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJWordCodeLegs
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLegsFaithfulOne
public import SymPlGH.Evaluation.Odd.Codes.PlaceLiveSupport
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWirePinTrace
public import SymPlGH.Algebra.Super.Split

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCode
public import SymPlGH.Evaluation.Odd.Record.Cell.CellReadersActionScaled
public import SymPlGH.Evaluation.Odd.Codes.PlaceGramCounit
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The faithfulness, the counit traces and the count of the comparison codes at the live corner
# See Lemma 15.17.

Lemma 15.17 (the count `d_B dim J = q²` of the points), Lemma 15.17 (the points of the opened
`J` act at the matching corner `z_c J^c`), Lemma 15.17 (the counit traces), Lemma 15.17 (last paragraph:
the opened code is the whole bundle `Σ_c J^c`, only the matching corner acts).

The comparison codes are the whole bundles, and their action by the legs of the chart lives at the places with
`x.1 = cellPairPt S` (`cellPinAct_of_legSupport`): the dead places act by zero. The premises of the readers are stated
at the live rows `jLiveRows` of the openings there:

* `JFaithfulLiveAt`: a vanishing combination of the slices has vanishing live rows (`jFaithfulLive_of_literal`, from
  the literal first-letter passages and the `t₀`-copy legs);
* `jLegs_sees_live`: the slices see a vector of the code only through its live rows (from the literal passages);
* `JPointCountLiveAt dP`: `dP · rank (live rows) = q²` at the physical scale `dP = d_phys = d_B M` (`cellDPhys`,
  Lemma 15.17: `M` the relative size of the far support), and `JVacBlockDimsLiveAt`, the vacuum block with the live
  dimension, which gives it at `M = 1` (`jPointCountLive_of_vacBlock`);
* `JScaledTraceCounitsLiveAt dP`: `tr ρ_h = dP conj (P₀ η)_h` with `P₀ = kerProj (live rows)`
  (`jScaledTraceCounitsLive_of_faithful`, at the scale of the count).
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
open SymPlGH.Algebra.Super (GradedStarSub GradedSimple gradedCommutantSub)

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (Dt : RNatSort → OpenedCode S) (L : CrossLaws Dt)

open scoped Notation.YB Notation.LObjY Notation.EActY Notation.CBaseY Notation.XW

variable {Dt}

/-- **The dead places act by zero** (Lemma 15.17, `cellPinAct_of_legSupport`). -/
theorem jLegs_dead (hw : ∀ j, (Dt (RNatSort.comp j)).word = keptWord Y ((XW) ⊗ (XW))) (j : Fin 2)
    (x' : oneSlotPt S × (Fine.wordTy (YB) ((CBaseY) (XW)) × Fine.wordTy (YB) ((CBaseY) (XW))))
    (hx : x'.1 ≠ cellPairPt S) : Y.cellLegsAct Dt Y.jHostChartW hw j ((cellPinProdE Y (hw j)).symm x') = 0 := by
  fin_cases j
  · show cellPinAct Y (cellLegR Y Y.jHostChartW) (cellLegL Y Y.jHostChartW)
      (Equiv.cast (congrArg (openedIdx S) (hw 0)) ((cellPinProdE Y (hw 0)).symm x')) = 0
    exact (cellPinAct_prodE_of_legSupport Y (hw 0) (jRealWord_pair_wire Y) (jRealWord_pair_wire Y)
      (cellLegR_actual Y (jHostChartW_actual Y)) (cellLegL_actual Y (jHostChartW_actual Y))
      (cellLegL_cut Y Y.jHostChartW) (cellLegRChart Y Y.jHostChartW)
      (cellMidR_legR_jHostChartW Y (jHostChartW_actual Y)) x').trans (ite_eq_right hx)
  · exact (cellLegsAct_comp1_prodE Y Dt hw x').trans (ite_eq_right hx)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
