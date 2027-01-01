module

public import SymPlGH.Evaluation.Odd.Record.HeadsAtOpened
public import SymPlGH.Evaluation.Odd.Codes.OpenedLeftAction
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The host action of the centre on the pair words, and the composite head cuts at a cell (Lemma 15.17)

Lemma 15.17 (the centre point `p_h` acts on the pair word by the host product, `λ_C(p_h)`),
Lemmas 15.17 and 13.19.

The centre point `h` of the code of the centre acts on the pair word of a fused letter by the host product on the head
letter, beside the identity on the rest of the pair: through the coordinates `w` of the opened word of the centre,
`σ_h = (Σ_w emb_(w h) A_w) ⊗ 1` with `A_w` the action of the coordinate `w` on the head letter
(`ResolvedChargedData.centreHostAction`, `placeSlice_centreHostAction`). It is an action by places when the
coordinates act through the range of the code, multiplicatively for the product of the opened word, unitally for its
unit, and with adjoints given by a star of the coordinates restricting to the cup of the code
(`centreHostAction_placeAction`); no point basis of the code is used. The place cuts of an action of the centre commute
with the opened readers of a comparison code when the slices cross by the crossing of the two codes
(`centreCut_comm_opened`); the centre sort is distinct from the comparison and old sorts (`centreLeg_nodup`); the
entries of a head cut refined by a place cut lie in the field when those of the place cut do (`headCut_centreCut_mem`).
With these, the head cuts of the old codes at their copied points refined by the places of the centre are the head cuts
of the frame at the cell (`RNatCell.headsAtOpened_of_centre`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
  SymPlGH.Decision.Spaces Word
open ResolvedChargedData ResolvedChargedData.ExtendedReaders
open scoped Kronecker

section Action

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} (Dt : RNatSort → OpenedCode S) (L : CrossLaws Dt)

namespace ResolvedChargedData

/-- **The host action of the centre on the pair word of a fused letter** (Lemma 15.17, `λ_C(p_h)`): the slice at `h` is
`(Σ_w emb_(w h) A_w) ⊗ 1`, `A_w` the action of the coordinate `w` of the opened word of the centre on the head letter,
beside the identity on the rest of the pair. -/
abbrev centreHostAction (A : Fin 2 → openedIdx S (Dt RNatSort.centre).word → Matrix (Fin q) (Fin q) ℂ) (j : Fin 2) :
    Matrix (WordIdx (fun _ : Fin (Charged.dLetters period) => q) (chargedPair period j))
      (((openedNewCodes Dt L).family.code (Sum.inr RNatSort.centre)).H ×
        WordIdx (fun _ : Fin (Charged.dLetters period) => q) (chargedPair period j)) ℂ :=
  openedLeftAction (K := (openedNewCodes Dt L).family.code (Sum.inr RNatSort.centre)) (Dt RNatSort.centre).emb (A j)
    (Fin q × Unit)

/-- **The host action of the centre acts on the head letter only.** -/
theorem placeSlice_centreHostAction (A : Fin 2 → openedIdx S (Dt RNatSort.centre).word → Matrix (Fin q) (Fin q) ℂ)
    (j : Fin 2) (h : ((openedNewCodes Dt L).family.code (Sum.inr RNatSort.centre)).H) :
    placeSlice (centreHostAction Dt L A j) h =
      openedVec (K := (openedNewCodes Dt L).family.code (Sum.inr RNatSort.centre)) (Dt RNatSort.centre).emb (A j) h ⊗ₖ
        (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ) :=
  placeSlice_openedLeftAction _ _ h

variable {Dt L}

/-- **The host action of the centre is an action by places** (Lemmas 15.17 and 13.19): the
coordinates of the opened word
act through the range of the code, multiplicatively for the product of the opened word and unitally for its unit, and
their adjoints are the combinations of a star of the coordinates restricting to the cup of the code. -/
theorem centreHostAction_placeAction {A : Fin 2 → openedIdx S (Dt RNatSort.centre).word → Matrix (Fin q) (Fin q) ℂ}
    (hrange : ∀ j v, ∑ w, ((Dt RNatSort.centre).emb * ((Dt RNatSort.centre).emb)ᴴ) w v • A j w = A j v)
    (hmul : ∀ j w w', A j w * A j w' = ∑ v, (Dt RNatSort.centre).mulW v (w, w') • A j v)
    (hunit : ∀ j, ∑ w, (Dt RNatSort.centre).unitW w () • A j w = 1)
    (Sz : Matrix (openedIdx S (Dt RNatSort.centre).word) (openedIdx S (Dt RNatSort.centre).word) ℂ)
    (hstar : ∀ j w, (A j w)ᴴ = ∑ v, Sz v w • A j v)
    (hS : ∀ c h, (((Dt RNatSort.centre).emb)ᴴ * Sz * (Dt RNatSort.centre).emb.map (starRingEnd ℂ)) c h =
      ((openedNewCodes Dt L).family.code (Sum.inr RNatSort.centre)).cup h c)
    (j : Fin 2) :
    ((openedNewCodes Dt L).family.code (Sum.inr RNatSort.centre)).PlaceAction (centreHostAction Dt L A j) :=
  openedLeftAction_placeAction (openedVec_mul (hrange j) (hmul j) (Dt RNatSort.centre).mulEq)
    (openedVec_unit (hrange j) (hunit j) (Dt RNatSort.centre).unitEq) (openedVec_dagger (hrange j) (hstar j) hS)

end ResolvedChargedData

end Action

section Cuts

variable {qP : ℕ} {Pr : Presentation qP qP} {R₀ : ResiduePalette Pr} {D : FramedProductData Pr R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}
  {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt}
  {Cd : (openedNewCodes Dt L).family.Coords} {k : ℕ} (R' : Cd.FrameResolution k)

namespace ResolvedChargedData

/-- **The centre sort is distinct from the comparison sort and the old sorts.** -/
theorem centreLeg_nodup (j : Fin 2) :
    [(srtJ (L := L)) j, (Sum.inl false : Bool ⊕ (openedNewCodes Dt L).τ), Sum.inl true,
      Sum.inr RNatSort.centre].Nodup := by
  refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (e | e | e)
    · exact absurd e (by simp [srtJ])
    · exact absurd e (by simp [srtJ])
    · exact RNatSort.noConfusion (Sum.inr.inj e)
  · simp
  · simp

variable {Lt : ResolvedLetters R'.toSlotFrame (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → Bool ⊕ (openedNewCodes Dt L).τ}
  {lrd : (a : Fin (2 * period)) → Fin (Fintype.card (Cd.X (letterSort a))) →
    Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  {X : ResolvedChargedData D period R'.toSlotFrame Lt letterSort lrd} {E : X.ExtendedReaders}

/-- **The entries of a head cut refined by a place cut lie in the field** when those of the place cut do. -/
theorem headCut_centreCut_mem (H₀ : E.HeadCuts) (s : Bool ⊕ (openedNewCodes Dt L).τ)
    (ρ : ∀ j, Matrix (WordIdx X.base.letterDim (X.pairOf j))
      (((openedNewCodes Dt L).family.code s).H × WordIdx X.base.letterDim (X.pairOf j)) ℂ)
    (hZ : ∀ j x p q, X.placeCut s (ρ j) x p q ∈ X.L.complexEmbedding.range) :
    ∀ j c x p q, (H₀.cut j c * X.placeCut s (ρ j) x) p q ∈ X.L.complexEmbedding.range := by
  intro j c x p q
  rw [Matrix.mul_apply]
  exact Subring.sum_mem _ fun r _ =>
    Subring.mul_mem _ (H₀.cutL_emb j c p r ▸ Set.mem_range_self _) (hZ j x r q)

end ResolvedChargedData

end Cuts

section Assembly

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

open scoped Notation.Lp Notation.cw

/-- **The head cuts of the old codes at their copied points refined by the places of the centre are the head cuts of
the frame at the cell** (for Lemma 15.17): for the head cuts,
legs and leg reads of the places of the old sorts and an action of the centre on the head letter with its laws (for
the host action of the centre, `centreHostAction` with `centreHostAction_placeAction`, `placeSlice_centreHostAction`,
`centreCut_comm_opened`, `headCut_centreCut_mem`, `centreLeg_nodup`), the refined head cuts, legs and leg reads. -/
theorem RNatCell.headsAtOpened_of_centre (Y : RNatCell S C finite) {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt}
    {Cd : (openedNewCodes Dt L).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
    (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
      (openedNewCodes Dt L).letterSort
      (pointReaders R'.toSlotFrame ((openedNewCodes Dt L).points R') ((openedNewCodes Dt L).readers R')))
    (E : X.ExtendedReaders) (hcross : ∀ j iL iR,
      X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl false)
          (headAction (Dt := Dt) (L := L) (copiedPt S) false j) iL *
        X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl true)
          (headAction (Dt := Dt) (L := L) (copiedPt S) true j) iR =
      X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl true)
          (headAction (Dt := Dt) (L := L) (copiedPt S) true j) iR *
        X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl false)
          (headAction (Dt := Dt) (L := L) (copiedPt S) false j) iL)
    (hcommL : ∀ j iL i,
      X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl false)
          (headAction (Dt := Dt) (L := L) (copiedPt S) false j) iL *
        X.legPairReader E.srt E.rs E.img E.act j i =
      X.legPairReader E.srt E.rs E.img E.act j i *
        X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl false)
          (headAction (Dt := Dt) (L := L) (copiedPt S) false j) iL)
    (hcommR : ∀ j iR i,
      X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl true)
          (headAction (Dt := Dt) (L := L) (copiedPt S) true j) iR *
        X.legPairReader E.srt E.rs E.img E.act j i =
      X.legPairReader E.srt E.rs E.img E.act j i *
        X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl true)
          (headAction (Dt := Dt) (L := L) (copiedPt S) true j) iR)
    (hrightL : ∀ j iL, actionReader (Y := WordIdx X.base.letterDim (X.pairOf j)) R'.toSlotFrame.mul
          (R'.copyImage (Sum.inl false) iL)
          (fun h => (placeSlice (headAction (Dt := Dt) (L := L) (copiedPt S) false j) h)ᴴ) *
        rightActThrough R'.toSlotFrame.mul (X.pairPass j)ᴴ =
      rightActThrough R'.toSlotFrame.mul (X.pairPass j)ᴴ *
        (actionReader (Y := WordIdx X.base.letterDim (X.pairOf j)) R'.toSlotFrame.mul
          (R'.copyImage (Sum.inl false) iL)
          (fun h => (placeSlice (headAction (Dt := Dt) (L := L) (copiedPt S) false j) h)ᴴ) ⊗ₖ
          (1 : Matrix (Fin k') (Fin k') ℂ)))
    (hrightR : ∀ j iR, actionReader (Y := WordIdx X.base.letterDim (X.pairOf j)) R'.toSlotFrame.mul
          (R'.copyImage (Sum.inl true) iR)
          (fun h => (placeSlice (headAction (Dt := Dt) (L := L) (copiedPt S) true j) h)ᴴ) *
        rightActThrough R'.toSlotFrame.mul (X.pairPass j)ᴴ =
      rightActThrough R'.toSlotFrame.mul (X.pairPass j)ᴴ *
        (actionReader (Y := WordIdx X.base.letterDim (X.pairOf j)) R'.toSlotFrame.mul
          (R'.copyImage (Sum.inl true) iR)
          (fun h => (placeSlice (headAction (Dt := Dt) (L := L) (copiedPt S) true j) h)ᴴ) ⊗ₖ
          (1 : Matrix (Fin k') (Fin k') ℂ)))
    (hmem : ∀ j iL iR p q,
      (X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl false)
          (headAction (Dt := Dt) (L := L) (copiedPt S) false j) iL *
        X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl true)
          (headAction (Dt := Dt) (L := L) (copiedPt S) true j) iR) p q ∈ X.L.complexEmbedding.range)
    (hnodup : ∀ j, ((E.rs j).w ++ ([Sum.inl false, Sum.inl true] : List X.base.sorts)).Nodup)
    (H₀ : E.HeadCuts) (e1 : H₀ = HeadCuts.ofPlaces E (Sum.inl false) (Sum.inl true)
        (fun j => headAction (Dt := Dt) (L := L) (copiedPt S) false j)
        (fun j => headAction (Dt := Dt) (L := L) (copiedPt S) true j)
        (fun j => headAction_placeAction (copiedPt S) false j) (fun j => headAction_placeAction (copiedPt S) true j)
        hcross hcommL hcommR hrightL hrightR hmem)
    (HL₀ : H₀.Legs) (e2 : HEq HL₀ (HeadCuts.placesLegs E (Sum.inl false) (Sum.inl true)
        (fun j => headAction (Dt := Dt) (L := L) (copiedPt S) false j)
        (fun j => headAction (Dt := Dt) (L := L) (copiedPt S) true j)
        (fun j => headAction_placeAction (copiedPt S) false j) (fun j => headAction_placeAction (copiedPt S) true j)
        hcross hcommL hcommR hrightL hrightR hmem hnodup))
    (LR₀ : H₀.LegReads HL₀) (e3 : HEq LR₀ (HeadCuts.placesLegReads E (Sum.inl false) (Sum.inl true)
        (fun j => headAction (Dt := Dt) (L := L) (copiedPt S) false j)
        (fun j => headAction (Dt := Dt) (L := L) (copiedPt S) true j)
        (fun j => headAction_placeAction (copiedPt S) false j) (fun j => headAction_placeAction (copiedPt S) true j)
        hcross hcommL hcommR hrightL hrightR hmem hnodup))
    (ρZ : ∀ j, Matrix (WordIdx X.base.letterDim (X.pairOf j))
      (((openedNewCodes Dt L).family.code (Sum.inr RNatSort.centre)).H × WordIdx X.base.letterDim (X.pairOf j)) ℂ)
    (hρZ : ∀ j, ((openedNewCodes Dt L).family.code (Sum.inr RNatSort.centre)).PlaceAction (ρZ j))
    (BZ : Fin 2 → ((openedNewCodes Dt L).family.code (Sum.inr RNatSort.centre)).H → Matrix (Fin q) (Fin q) ℂ)
    (e4 : ∀ j h, placeSlice (ρZ j) h = BZ j h ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ))
    (hcrossZ : ∀ j c x, H₀.cut j c * X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inr RNatSort.centre)
          (ρZ j) x =
      X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inr RNatSort.centre)
          (ρZ j) x * H₀.cut j c)
    (hcommZ : ∀ j c x i, X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inr RNatSort.centre)
          (ρZ j) x *
        (H₀.cut j c * X.legPairReader E.srt E.rs E.img E.act j i) =
      (H₀.cut j c * X.legPairReader E.srt E.rs E.img E.act j i) *
        X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inr RNatSort.centre)
          (ρZ j) x)
    (hrightZ : ∀ j x, actionReader (Y := WordIdx X.base.letterDim (X.pairOf j)) R'.toSlotFrame.mul
          (R'.copyImage (Sum.inr RNatSort.centre) x)
          (fun h => (placeSlice (ρZ j) h)ᴴ) * rightActThrough R'.toSlotFrame.mul (X.pairPass j)ᴴ =
      rightActThrough R'.toSlotFrame.mul (X.pairPass j)ᴴ *
        (actionReader (Y := WordIdx X.base.letterDim (X.pairOf j)) R'.toSlotFrame.mul
          (R'.copyImage (Sum.inr RNatSort.centre) x)
          (fun h => (placeSlice (ρZ j) h)ᴴ) ⊗ₖ (1 : Matrix (Fin k') (Fin k') ℂ)))
    (hmemZ : ∀ j c x p q,
      (H₀.cut j c * X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inr RNatSort.centre)
          (ρZ j) x) p q ∈ X.L.complexEmbedding.range)
    (hnodupZ : ∀ j, ((E.rs j).w ++ (HL₀.w j ++ ([Sum.inr RNatSort.centre] : List X.base.sorts))).Nodup)
    (e5 : ∀ j, (fun (cy : ((openedNewCodes Dt L).family.code (Sum.inr RNatSort.centre)).H ×
        WordIdx (fun _ : Fin (Charged.dLetters period) => q) (chargedPair period j)) y =>
          (placeSlice (ρZ j) cy.1)ᴴ cy.2 y) ∈ (Lp).currentCodeMapBank (shores (cw (chargedPair period j)))
      (Fin.append (shores (openedKeptWord D period (Dt RNatSort.centre).word)) (shores (cw (chargedPair period j))))
      (currents (cw (chargedPair period j)))
      (Fin.append (currents (openedKeptWord D period (Dt RNatSort.centre).word)) (currents (cw (chargedPair period j))))
      (pairPinChart D period j)
      (orderedProductChart (openedKeptChart S (Dt RNatSort.centre).word * (Dt RNatSort.centre).emb)
        (pairPinChart D period j))) :
    Y.HeadsAtOpened rfl R' X E (H₀.refinePlace (Sum.inr RNatSort.centre) ρZ hρZ hcrossZ hcommZ hrightZ hmemZ)
      (HeadCuts.refinePlaceLegs (hρZ := hρZ) (hcross := hcrossZ) (hcomm := hcommZ) (hright := hrightZ)
        (hmem := hmemZ) HL₀ hnodupZ)
      (HeadCuts.refinePlaceReads (hρZ := hρZ) (hcross := hcrossZ) (hcomm := hcommZ) (hright := hrightZ)
        (hmem := hmemZ) HL₀ hnodupZ LR₀) :=
  ⟨hcross, hcommL, hcommR, hrightL, hrightR, hmem, hnodup, H₀, e1, HL₀, e2, LR₀, e3, ρZ, hρZ, BZ, e4, hcrossZ, hcommZ,
    hrightZ, hmemZ, hnodupZ, e5, rfl, HEq.rfl, HEq.rfl⟩

end Assembly

end SymPlGH.Evaluation.Odd.Record
