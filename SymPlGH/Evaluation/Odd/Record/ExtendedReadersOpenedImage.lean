module

public import SymPlGH.Evaluation.Odd.Record.ExtendedReadersOpened
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreField

/-!
# The images of the coordinates of the comparison codes at the slots lie in the field of the record (Lemma 15.17)

Lemma 15.17 (the action of the opened `J` on the pair), Lemma 15.17 (the copies at the slots of a
sort), Theorem 15.20 (the scalars of the codes in the field), Lemma 13.19 (the images `γ_j(e_c)` of the coordinates in
the regular frame).

The image of a coordinate `h` of a comparison code at a slot is `ι^* γ_x(h)` (`FrameResolution.image_mk`), so it is
over every field closed under the conjugation that contains the coordinates `ι` of the resolution and the slot
embeddings `γ` of the coordinates (`copyImage_overL`). Hence:

* `ResolvedChargedData.imgJ_mem_range`: the images `img j i x` of the comparison codes at the slots have their entries
  in the record field;
* `ResolvedChargedData.extendedReadersOfOpened_img_mem`: the same for the images of the readers of the fused letters
  from the action of the comparison codes (`extendedReadersOfOpened`);
* `ResolvedChargedData.extendedReadersOfOpened_img_mem_cell`: the same when the field contains the entries of the code
  of the centre of a cell and of the slot embeddings (`RNatCell.centreEntries`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record SymPlGH.Decision.Spaces Word

variable {qP : ℕ} {Pr : Presentation qP qP} {R₀ : ResiduePalette Pr} {D : FramedProductData Pr R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}
  {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt} {Cd : (openedNewCodes Dt L).family.Coords} {k : ℕ}
  {R' : Cd.FrameResolution k} {Lt : ResolvedLetters R'.toSlotFrame (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → Bool ⊕ (openedNewCodes Dt L).τ}
  {lrd : (a : Fin (2 * period)) → Fin (Fintype.card (Cd.X (letterSort a))) →
    Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period R'.toSlotFrame Lt letterSort lrd) (J : OpenedCompReaders Dt L R')

namespace ResolvedChargedData

/-- **The images of the coordinates of the comparison codes at the slots lie in the record field** when the
coordinates of the resolution and the slot embeddings of the coordinates are over the field. -/
theorem imgJ_mem_range (hR : MatOverL X.L R'.ι) (hg : ∀ s x, MatOverL X.L (Cd.gmat s x)) (j : Fin 2)
    (i : Fin (X.base.slots ((srtJ (L := L)) j))) (h : ΛJ (L := L) j) (t : Fin X.base.rdim) :
    X.imgJ j i h t ∈ X.L.complexEmbedding.range :=
  copyImage_overL X.conj X.hconj R' hR hg _ i h t

/-- **The images of the readers of the fused letters from the action of the comparison codes lie in the record
field** when the coordinates of the resolution and the slot embeddings of the coordinates are over the field. -/
theorem extendedReadersOfOpened_img_mem
    (hmem : ∀ j (i : Fin (X.base.slots ((srtJ (L := L)) j))) p q,
      X.openedReaderJ J j i p q ∈ X.L.complexEmbedding.range)
    (hright : X.ActionReadersRight (srtJ (L := L)) (Λ := ΛJ (L := L)) (X.imgJ) (X.actJ J))
    (hR : MatOverL X.L R'.ι) (hg : ∀ s x, MatOverL X.L (Cd.gmat s x)) :
    ∀ j t i x r, (X.extendedReadersOfOpened J hmem hright).img j t i x r ∈ X.L.complexEmbedding.range :=
  fun j _ _ x r => X.imgJ_mem_range hR hg j _ x r

variable {q : ℕ} {P : Presentation q q} {R₁ : ResiduePalette P} {D₁ : FramedProductData P R₁}
  {pair₁ : OddSupportPair (FramedCyclicPresentation.localPalette D₁ period)}
  {S₁ : ChargedSupportInputs D₁ period pair₁} {C : FramedCyclicPresentation D₁ period} {finite : C.HasFiniteRawType}
  [Nonempty pair₁.rightSupport] [Nonempty pair₁.leftSupport] {Y : RNatCell S₁ C finite}

/-- **The images of the readers of the fused letters from the action of the comparison codes lie in the record
field** when the field contains the coordinates of the resolution and the entries of the code of the centre of a cell
and of the slot embeddings (`RNatCell.centreEntries`). -/
theorem extendedReadersOfOpened_img_mem_cell
    (hmem : ∀ j (i : Fin (X.base.slots ((srtJ (L := L)) j))) p q,
      X.openedReaderJ J j i p q ∈ X.L.complexEmbedding.range)
    (hright : X.ActionReadersRight (srtJ (L := L)) (Λ := ΛJ (L := L)) (X.imgJ) (X.actJ J))
    (hR : MatOverL X.L R'.ι) (hE : ∀ z ∈ RNatCell.centreEntries Y Cd, z ∈ X.L.complexEmbedding.range) :
    ∀ j t i x r, (X.extendedReadersOfOpened J hmem hright).img j t i x r ∈ X.L.complexEmbedding.range :=
  X.extendedReadersOfOpened_img_mem J hmem hright hR fun s x => RNatCell.centreEntries_gmat hE s x

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
