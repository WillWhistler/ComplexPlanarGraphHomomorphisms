module

public import SymPlGH.Evaluation.Odd.Record.LegsSecondComparisonCut
public import SymPlGH.Evaluation.Odd.Record.CellsJCutLawInputsOf
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCutScale
public import SymPlGH.Evaluation.Odd.Record.Cell.CellDiagOfWhole
public import SymPlGH.Evaluation.Odd.Record.Cell.CellGradeFlips
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreLetterData
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The second-leg comparison at the whole diagonal instance

The second-leg comparison at the whole diagonal instance (Lemma 15.17): at the comparison laws of the cell
and the whole diagonal data, all inputs of `legsSecondComparison_of_cut` hold (`legsSecondComparison_whole`).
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
open ComplexRecordData (codeBlock)
open scoped Kronecker

open SymPlGH.Evaluation.Odd SymPlGH.Even.Record
namespace RNatCell

set_option quotPrecheck false

open scoped Notation.LObjY Notation.XW

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (hper : 2 < period)

set_option hygiene false in
local notation "Ju" => Y.jCutLawInputsOf.toCompData

set_option hygiene false in
local notation "Scu" => Y.cellSorts Y.gradeLetterDataOld Y.centreLetterDataOld (Ju).comp

set_option hygiene false in
local notation "Ku" => (fun j : Fin 2 => ((Scu) (.comp j)).K.code.P.rank)

set_option hygiene false in
local notation "Du" => (fun j : Fin 2 => CellDiagData.ofWhole ((Scu) (.comp j)).Hd)

set_option hygiene false in
local notation "Dtu" => cellCodes Y (Y.sortsLeftD hper (Scu) (Ku) (Du))

set_option maxHeartbeats 2400000 in
/-- At the comparison laws of the cell and the whole diagonal data, the scaled action by the legs satisfies the
second-leg comparison (Lemma 15.17). -/
theorem legsSecondComparison_whole (L : CrossLaws (Dtu))
    (hw : ∀ j, ((Dtu) (RNatSort.comp j)).word = keptWord Y ((XW) ⊗ (XW))) :
    Y.LegsSecondComparison L (openedPointAction (Dtu) L
      (fun j x => (1 * jCutScale (Ju)) • Y.cellLegsAct (Dtu) Y.jHostChartW hw j x)) := by
  have hk : ∀ j, (Ku) j = (Y.jCutWordCode (Ju).Dm (Ju).n (Ju).h (Ju).hs).code.P.rank := fun _ => by
    kernel_refl
  have hV : ∀ t m, ((Dtu) t).passV m = restrictProbePassage (srcMat D m) (((Dtu) t).passW m) :=
    fun _ _ => rfl
  kernel_exact Y.legsSecondComparison_of_cut hper Y.gradeLetterDataOld Y.centreLetterDataOld (Ju) (Ku)
    (kterm% (Du)) L hk (Dw := Y.jFineCut.endCutPassW Y.jEndScale) (Dc := Y.jFineCut.cEndCutPass Y.jEndScale)
    (kterm% Y.jCutLawInputsOf.facts.reads) (kterm% Y.jCutLawInputsOf.facts.maps)
    hw (1 * jCutScale (Ju)) (kterm% (one_mul (jCutScale (Ju)))) hV

end RNatCell
end SymPlGH.Evaluation.Odd.Record
