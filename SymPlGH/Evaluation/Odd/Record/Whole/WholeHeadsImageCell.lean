module

public import SymPlGH.Evaluation.Odd.Record.CarriedAdjRelUnit
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeRelUnitHeads
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Whole.Notation

/-!
# The heads in the image of the slices and of the adjoint carried fibres at the whole bundle (Lemma 15.17)

See Lemma 15.17.

At the comparison codes of the whole bundle, with the action by `c` times the legs of the chart of the host letters a
place action, the relative units are natural from the pair passage through the carrier of the old codes at the first
letter of the pair (`sortsLeftD_pairFirst_rel`), so the slices at the relative units are the cable blocks beside the
identity (`whole_relUnit_heads`) and the adjoint carried fibres there are the transposed cable blocks on the second
letter (`whole_carriedAdj_relUnit`). Hence the head slices of the old codes lie in the span of the slices
(`whole_heads_inImage`) and the carried head block in the span of the adjoint carried fibres
(`whole_carriedHeads_inImage`).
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
open ComplexRecordData (codeBlock carriedFibre)
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.XW Notation.kcW_DdW_etc

variable (hper : 2 < period) (sc : RNatSort → CellSortCode Y)

/-- **The head slices of the old codes lie in the span of the comparison slices at the whole
bundle** (Lemma 15.17): for the action of a comparison code by `c` times the legs of the chart of
the host letters, a place
action, the head slice `B_(r_o p) ⊗ 1` of either old code at its copied point is a combination of the slices. -/
theorem whole_heads_inImage (L : CrossLaws (DtW))
    (hw : ∀ j, ((DtW) (RNatSort.comp j)).word = keptWord Y ((XW) ⊗ (XW))) (c : ℂ) (j : Fin 2)
    (hρ : ((openedNewCodes (DtW) L).family.code (Sum.inr (RNatSort.comp j))).PlaceAction
      (openedPointAction (DtW) L (fun j x => c • Y.cellLegsAct (DtW) Y.jHostChartW hw j x) j))
    (o : Bool) (p : ((openedNewCodes (DtW) L).family.code (Sum.inl o)).H) :
    ∃ u : ((openedNewCodes (DtW) L).family.code (Sum.inr (RNatSort.comp j))).H → ℂ,
      placeSlice (ResolvedChargedData.headAction (Dt := DtW) (L := L) (copiedPt S) o j) p =
        ∑ h, u h • placeSlice (openedPointAction (DtW) L
          (fun j x => c • Y.cellLegsAct (DtW) Y.jHostChartW hw j x) j) h :=
  heads_inImage_of (DtW) L j _ (Y.sortsRelD hper sc kcW DdW (.comp j))
    (Y.whole_relUnit_heads hper sc L hw c j _ (Y.sortsLeftD_pairFirst_rel hper sc kcW DdW L j) hρ) o p

end RNatCell

end SymPlGH.Evaluation.Odd.Record
