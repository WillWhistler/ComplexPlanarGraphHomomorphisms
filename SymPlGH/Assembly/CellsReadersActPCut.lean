module

public import SymPlGH.Assembly.CellsReadersActFaithfulCut
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCrossDiag
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeSourcesBridges
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleOpened
public import SymPlGH.Evaluation.Odd.Codes.FrobCodeCompress
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostUnitNorm
public import SymPlGH.Evaluation.Odd.Record.Cell.CellStrandSquares
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJNaturalDiag
public import SymPlGH.Evaluation.Odd.Record.CompiledChoiceInputs
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedReadersNatural
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsLamConj
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Assembly.Notation

/-!
# The readers of the comparison codes with the counts of their pieces, on sub-codes at every cell
# See Lemmas 15.17 and 15.16.

See Lemmas 15.17 and 15.16.

For `c` times the action by the legs of the chart of the host letters, `c` a real value of a nonzero element of the
field, at old codes whose comparison codes are opened on any sub-code:

* `RNatCell.jScaledActsByLegs`: the action is by legs (`RNatCell.ActsByLegs`), from the chart through `Λ` giving the
  same action;
* `RNatCell.JScaledPieceCountsAt`: the readers of every action with these slices are cut by head cuts into pieces with
  the counts of the block dimension of the cell at every charged datum (`FusedHeadPieceCounts`);
* `RNatCell.cellReadersActP_ofNatural`: from the place actions, the naturality for the passages and the piece counts,
  **the readers of the comparison codes acting by legs with the counts of their head pieces** (`CellReadersActP`);
  no rank of the places and no trace of the slices is used;
* `cellsJCodesD_ofPieceCounts`: the same at every cell on the sub-codes of the comparison codes on the cut range.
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record Word

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (Dt : RNatSort → OpenedCode S) (L : CrossLaws Dt)

open scoped Notation.EActY

/-- **The piece counts of the scaled legs** (Lemmas 15.17 and 15.16): at every resolution of the
regular frame, the readers of every action of the comparison codes whose slices are those of `c` times the action by
the legs of the chart of the host letters are cut by head cuts into pieces with the counts of the block dimension of
the cell, at every charged datum over the frame. -/
def JScaledPieceCountsAt (hw : Y.JLegsWords Dt) (c : ℂ) : Prop :=
  ∀ {Cd : (openedNewCodes Dt L).family.Coords} {k : ℕ} (R' : Cd.FrameResolution k) (J : OpenedCompReaders Dt L R'),
    J.ρ = openedPointAction Dt L (fun j x => c • Y.cellLegsAct Dt Y.jHostChartW hw j x) →
      FusedHeadPieceCounts Y Y.countScale J

/-- **The centre selects on the readers of the scaled legs** (Lemma 15.17): at every
resolution of the regular frame, the centre selects on the readers of `c` times the action by the legs of the chart of
the host letters (`RNatCell.LegsCentreSelector`), and the action compares on the second leg
(`RNatCell.LegsSecondComparison`). -/
def JScaledSelectorAt (hw : Y.JLegsWords Dt) (c : ℂ) : Prop :=
  (∀ {Cd : (openedNewCodes Dt L).family.Coords} {k : ℕ} (R' : Cd.FrameResolution k),
    Y.LegsCentreSelector L R' (openedPointAction Dt L (fun j x => c • Y.cellLegsAct Dt Y.jHostChartW hw j x))) ∧
    Y.LegsSecondComparison L (openedPointAction Dt L (fun j x => c • Y.cellLegsAct Dt Y.jHostChartW hw j x))

variable {Dt}

/-- **The scaled legs of the chart of the host letters act by legs** (Lemma 15.17): through the chart `Λ ≫ χ`, which
crosses the right actions of the blocks, is natural and fixed, and gives the same action. -/
theorem jScaledActsByLegs (hw : Y.JLegsWords Dt) (hcross : Y.LegsCrossBlocks Y.jHostChartLam)
    (hT : openedPointAction Dt L (Y.cellLegsAct Dt Y.jHostChartW hw) =
      openedPointAction Dt L (Y.cellLegsAct Dt (Y.cellLamH ≫ Y.jHostChartW) hw))
    (c : ℂ) (hcF : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = c) :
    Y.ActsByLegs L (openedPointAction Dt L (fun j x => c • Y.cellLegsAct Dt Y.jHostChartW hw j x)) := by
  refine ⟨_, Y.cellLamH ≫ Y.jHostChartW, hw, c, hcF,
    (EActY).comp_mem Y.cellLamH_actual Y.jHostChartW_actual, ?_, Y.jHostChartLam_eq_comp ▸ hcross,
    Y.jHostChartLam_eq_comp ▸ Y.legsNatural_jHostChartLam, Y.jHostChartLam_eq_comp ▸ Y.legsFixed_jHostChartLam,
    Y.jRealWord_pair_wire, Y.jHostChartLam_eq_comp ▸ Y.legsCrossBlocksL_jHostChartLam,
    Y.conjNatE_lamComp Y.conjNatE_jHostChartW⟩
  funext j
  rw [openedPointAction_smul, openedPointAction_smul]
  exact congrArg (c • ·) (congrFun hT j)

/-- **The readers of the comparison codes acting by legs, with the counts of their head pieces, from natural place
actions and piece counts** (Lemmas 15.17 and 15.16): `c` times the action by the legs of the chart
of the host letters, with its place actions, natural for the passages, the split counts of the pieces of its readers
and the selector of the centre on its readers. -/
def cellReadersActP_ofNatural (hw : Y.JLegsWords Dt) (hcross : Y.LegsCrossBlocks Y.jHostChartLam)
    (hT : openedPointAction Dt L (Y.cellLegsAct Dt Y.jHostChartW hw) =
      openedPointAction Dt L (Y.cellLegsAct Dt (Y.cellLamH ≫ Y.jHostChartW) hw))
    (c : ℂ) (hcF : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = c)
    (hcR : star c = c) (hρ : Y.JScaledPlaceActionsAt Dt L hw c) (hnat : Y.JScaledNaturalAt Dt L hw c)
    (hpc : Y.JScaledPieceCountsAt Dt L hw c) (hsel : Y.JScaledSelectorAt Dt L hw c) : Y.CellReadersActP Dt L :=
  fun R' =>
  ⟨⟨openedCompReadersOf R' (fun j x => c • Y.cellLegsAct Dt Y.jHostChartW hw j x)
      (scaledLegs_algebraic hw c Y.jHostChartW_actual hcF)
      (scaledLegs_actualAdj L hw c Y.jHostChartW_actual hcF hcR) hρ,
    Y.jScaledActsByLegs L hw hcross hT c hcF, hsel.1 R', hsel.2⟩,
   OpenedCompReaders.pairRight_of_natural
    (openedCompReadersOf R' (fun j x => c • Y.cellLegsAct Dt Y.jHostChartW hw j x)
      (scaledLegs_algebraic hw c Y.jHostChartW_actual hcF)
      (scaledLegs_actualAdj L hw c Y.jHostChartW_actual hcF hcR) hρ) hnat,
   hpc R' _ rfl⟩

end RNatCell

set_option quotPrecheck false
set_option linter.unusedVariables false
open scoped Notation.SCc_BaseC_etc Notation.HWc_cSc

end SymPlGH.Evaluation.Odd.Record
