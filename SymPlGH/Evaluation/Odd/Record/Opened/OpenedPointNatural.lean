module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedReadersOfAction

/-!
# The action of a comparison code realized in an opened word is natural slice by slice (Lemmas 15.17 and 13.19)

Lemma 15.17, Section 15 (`X` is brought from the exterior past `V^v` by its half-passage and acts in the
middle), Lemma 13.19.

The slices of the action matrix of a comparison code realized in an opened word are the passed partitions of the
actions of the coordinates of the word (`CodeOpening.pointAction_slice`). From the action square of the coordinates
they are natural for the passage of every code through the pair and through the code
(`CodeOpening.pointTheta_natural`): this is the slicewise naturality that the right linearity of the opened readers
takes (`ResolvedChargedData.openedReaders_right`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record SymPlGH.Decision.Spaces Word
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt}

/-- **The action of a comparison code realized in an opened word is natural slice by slice** (Lemma 15.17): from the
action square of the coordinates of the word, for the passage of every code through the pair and through the code. -/
theorem openedPointAction_sliceNatural
    (Act : ∀ j, openedIdx S (Dt (RNatSort.comp j)).word →
      Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ) (j : Fin 2)
    (hAct : ∀ t a c w, passageBlock
      ((frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass t) a c * Act j w =
      ∑ h₁, ∑ h₂, ∑ w', (openedCodeOpening Dt L (RNatSort.comp j)).cable t (w', h₂) (h₁, w) • (Act j w' *
        (passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass t) h₁ c ⊗ₖ
          passageBlock ((pairRestCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass t) a h₂)))
    (t : Bool ⊕ (openedNewCodes Dt L).τ) :
    PassReaderNatural ((frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass t)
      ((openedNewCodes Dt L).family.T t (Sum.inr (RNatSort.comp j))) (placeSlice (openedPointAction Dt L Act j)) :=
  (openedCodeOpening Dt L (RNatSort.comp j)).pointTheta_natural j (Act j) hAct t

end SymPlGH.Evaluation.Odd.Record
