module

public import SymPlGH.Evaluation.Odd.Record.ImgInFieldDef
public import SymPlGH.Evaluation.Odd.Record.ExtendedReadersOpenedImage

/-!
# The images of the coordinates at the slots lie in the field of the record at the opened readers (Lemma 15.17)

Lemmas 15.17 and 15.23 and Section 13.

At the readers of the fused letters from the action of the comparison codes (`extendedReadersOfOpened`) the images of
the coordinates at the slots are `ι^* γ_x`, so they lie in the record field when the field contains the coordinates of
the resolution and the entries of the code of the centre of the cell and of the slot embeddings
(`RNatCell.imgInField_extendedReadersOfOpened`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record SymPlGH.Decision.Spaces Word

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

namespace RNatCell

variable {Y : RNatCell S C finite} {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt}
  {Cd : (openedNewCodes Dt L).family.Coords} {k' : ℕ} {R' : Cd.FrameResolution k'}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
    (openedNewCodes Dt L).letterSort
    (pointReaders R'.toSlotFrame ((openedNewCodes Dt L).points R') ((openedNewCodes Dt L).readers R')))
  (J : OpenedCompReaders Dt L R')

/-- **The images of the coordinates at the slots lie in the field of the record at the opened readers**
(`ImgInField` at `extendedReadersOfOpened`), when the field contains the coordinates of the resolution and the entries
of the code of the centre of the cell and of the slot embeddings. -/
theorem imgInField_extendedReadersOfOpened
    (hmem : ∀ j (i : Fin (X.base.slots ((ResolvedChargedData.srtJ (L := L)) j))) p q,
      X.openedReaderJ J j i p q ∈ X.L.complexEmbedding.range)
    (hright : X.ActionReadersRight (ResolvedChargedData.srtJ (L := L)) (Λ := ResolvedChargedData.ΛJ (L := L))
      (X.imgJ) (X.actJ J))
    (hR : MatOverL X.L R'.ι) (hE : ∀ z ∈ RNatCell.centreEntries Y Cd, z ∈ X.L.complexEmbedding.range) :
    ImgInField X (X.extendedReadersOfOpened J hmem hright) := by
  intro j t i x r
  exact X.extendedReadersOfOpened_img_mem_cell J hmem hright hR hE j t i x r

end RNatCell

end SymPlGH.Evaluation.Odd.Record
