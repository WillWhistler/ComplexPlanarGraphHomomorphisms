module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellImgInField
public import SymPlGH.Evaluation.Odd.Record.HeadsAtOpenedReads

/-!
# The images of the coordinates at the refined readers lie in the field (Lemmas 15.17 and 15.18)

Section 13 and Lemmas 15.17 and 15.18.

The refined readers `E′ = (E_c Θ_i)` of head cuts `E_c` read on their legs (`HeadCuts.refinedExtended`) are read along
the legs of `Θ_i` followed by the legs of the cut, with the images of `Θ_i` on the first and those of the cut on the
others. So the images lie in the field when those of `Θ_i` and of the legs of the cut do
(`RNatCell.imgInField_refined`). At the head cuts of the copied points of the two old codes the images of the legs of
the cut are copy images of the points of the codes, which lie in the field when the resolution and the entries of the
code of the centre and of the slot embeddings do (`RNatCell.HeadsAtOpened.imgInField_cell`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record SymPlGH.Evaluation.Frames.CodeFamily
open ResolvedChargedData.ExtendedReaders

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

namespace RNatCell

section Images

variable {N : FrobNewCodes S} {Cd : N.family.Coords} {k' : ℕ} {R' : Cd.FrameResolution k'}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
  {E : X.ExtendedReaders} {H : E.HeadCuts} {HL : H.Legs} (LR : H.LegReads HL)

/-- **The images of the coordinates at the refined readers lie in the field** when those of `Θ_i` and of the legs of
the cut do (Lemma 15.17): along the legs of `Θ_i` the images are those of `Θ_i`, along the legs of the cut those of the
cut. -/
theorem imgInField_refined (hI : ImgInField X E)
    (hLR : ∀ j t i x r, LR.img j t i x r ∈ X.L.complexEmbedding.range) :
    ImgInField X (H.refinedExtended HL LR) := by
  intro j t i x r
  show ReaderSystem.appendImg (E.img j) (LR.img j) t i x r ∈ _
  unfold ReaderSystem.appendImg
  by_cases h : t.1 < (E.rs j).w.length
  · simp only [dite_eq_left h]
    exact hI _ _ _ _ _
  · simp only [dite_eq_right h]
    exact hLR _ _ _ _ _

end Images

section Heads

variable {cell : RNatCell S C finite} {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt}
  {Cd : (openedNewCodes Dt L).family.Coords} {k' : ℕ} {R' : Cd.FrameResolution k'}
  {X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
    (openedNewCodes Dt L).letterSort
    (pointReaders R'.toSlotFrame ((openedNewCodes Dt L).points R') ((openedNewCodes Dt L).readers R'))}
  {E : X.ExtendedReaders} {H : E.HeadCuts} {HL : H.Legs} {LR : H.LegReads HL}

/-- **The images of the coordinates at the refined readers of the head cuts of the copied points lie in the field**
(Lemma 15.17) when those of `Θ_i` do and the field holds the coordinates of the resolution and the entries of the code
of the centre and of the slot embeddings: the images of the legs of the cut are the copy images of the points. -/
theorem HeadsAtOpened.imgInField_cell (hHA : cell.HeadsAtOpened rfl R' X E H HL LR) (hI : ImgInField X E)
    (hR : MatOverL X.L R'.ι) (hE : ∀ z ∈ RNatCell.centreEntries cell Cd, z ∈ X.L.complexEmbedding.range) :
    ImgInField X (H.refinedExtended HL LR) :=
  imgInField_refined X LR hI (hHA.img_mem fun s i x r =>
    copyImage_overL X.conj X.hconj R' hR (fun s x => RNatCell.centreEntries_gmat hE s x) s i x r)

end Heads

end RNatCell

end SymPlGH.Evaluation.Odd.Record
