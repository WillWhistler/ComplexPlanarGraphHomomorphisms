module

public import SymPlGH.Evaluation.Odd.Record.HeadsAtOpened
public import SymPlGH.Evaluation.Odd.Fine.PlaceCutPlacesUnique

/-!
# The parts of the refined head cuts at the copied points (Lemmas 15.16 and 15.17)

Lemmas 15.16 and 15.17 (the centre cut), Lemma 15.17.

At the head cuts of the copied points of the two old codes refined by the places of the centre
(`RNatCell.HeadsAtOpened`), there is an action `ρ_Z` of the code of the centre with: the place cuts of the two old sorts
at the head actions of their copied points commuting with each other and with the readers of the fused letters, the
place cuts of the centre commuting with the products of those place cuts and with the readers of the fused letters,
and every head cut the product `D^L_(i_L) D^R_(i_R) D^Z_x` (`RNatCell.HeadsAtOpened.parts`): the inputs of the
sandwich of a refined piece by the place cuts of its position. The place pair of a nonzero head cut does not depend on
the decomposition (`RNatCell.HeadsAtOpened.cut_places_unique`): the vacuum of a live piece is one choice.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open ResolvedChargedData ResolvedChargedData.ExtendedReaders
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

namespace RNatCell.HeadsAtOpened

variable {cell : RNatCell S C finite} {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt}
  {Cd : (openedNewCodes Dt L).family.Coords} {k' : ℕ} {R' : Cd.FrameResolution k'}
  {X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
    (openedNewCodes Dt L).letterSort
    (pointReaders R'.toSlotFrame ((openedNewCodes Dt L).points R') ((openedNewCodes Dt L).readers R'))}
  {E : X.ExtendedReaders} {H : E.HeadCuts} {HL : H.Legs} {LR : H.LegReads HL}

/-- **The parts of the refined head cuts at the copied points** (Lemmas 15.16 and 15.17): an action `ρ_Z` of
the code of the centre, the place cuts of the old sorts at the head actions commuting with each other and with the
readers of the fused letters, the place cuts of the centre commuting with their products and with the readers, and
every head cut `D^L_(i_L) D^R_(i_R) D^Z_x`. -/
theorem parts (h : cell.HeadsAtOpened rfl R' X E H HL LR) :
    ∃ ρZ : ∀ j, Matrix (WordIdx X.base.letterDim (X.pairOf j))
      (((openedNewCodes Dt L).family.code (Sum.inr RNatSort.centre)).H × WordIdx X.base.letterDim (X.pairOf j)) ℂ,
      (∀ j, ((openedNewCodes Dt L).family.code (Sum.inr RNatSort.centre)).PlaceAction (ρZ j)) ∧
      (∀ j iL iR,
        X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl false)
            (headAction (Dt := Dt) (L := L) (copiedPt S) false j) iL *
          X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl true)
            (headAction (Dt := Dt) (L := L) (copiedPt S) true j) iR =
        X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl true)
            (headAction (Dt := Dt) (L := L) (copiedPt S) true j) iR *
          X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl false)
            (headAction (Dt := Dt) (L := L) (copiedPt S) false j) iL) ∧
      (∀ j iL i,
        X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl false)
            (headAction (Dt := Dt) (L := L) (copiedPt S) false j) iL *
          X.legPairReader E.srt E.rs E.img E.act j i =
        X.legPairReader E.srt E.rs E.img E.act j i *
          X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl false)
            (headAction (Dt := Dt) (L := L) (copiedPt S) false j) iL) ∧
      (∀ j iR i,
        X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl true)
            (headAction (Dt := Dt) (L := L) (copiedPt S) true j) iR *
          X.legPairReader E.srt E.rs E.img E.act j i =
        X.legPairReader E.srt E.rs E.img E.act j i *
          X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl true)
            (headAction (Dt := Dt) (L := L) (copiedPt S) true j) iR) ∧
      (∀ j iL iR x,
        X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl false)
            (headAction (Dt := Dt) (L := L) (copiedPt S) false j) iL *
          X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl true)
            (headAction (Dt := Dt) (L := L) (copiedPt S) true j) iR *
          X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inr RNatSort.centre) (ρZ j) x =
        X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inr RNatSort.centre) (ρZ j) x *
          (X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl false)
            (headAction (Dt := Dt) (L := L) (copiedPt S) false j) iL *
          X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl true)
            (headAction (Dt := Dt) (L := L) (copiedPt S) true j) iR)) ∧
      (∀ j iL iR x i, X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inr RNatSort.centre) (ρZ j) x *
          (X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl false)
            (headAction (Dt := Dt) (L := L) (copiedPt S) false j) iL *
          X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl true)
            (headAction (Dt := Dt) (L := L) (copiedPt S) true j) iR *
          X.legPairReader E.srt E.rs E.img E.act j i) =
        (X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl false)
            (headAction (Dt := Dt) (L := L) (copiedPt S) false j) iL *
          X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl true)
            (headAction (Dt := Dt) (L := L) (copiedPt S) true j) iR *
          X.legPairReader E.srt E.rs E.img E.act j i) *
          X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inr RNatSort.centre) (ρZ j) x) ∧
      ∀ j (c : H.Cut j), ∃ (iL : Fin (X.base.slots (Sum.inl false))) (iR : Fin (X.base.slots (Sum.inl true)))
        (x : Fin (X.base.slots (Sum.inr RNatSort.centre))),
        H.cut j c = X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl false)
            (headAction (Dt := Dt) (L := L) (copiedPt S) false j) iL *
          X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl true)
            (headAction (Dt := Dt) (L := L) (copiedPt S) true j) iR *
          X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inr RNatSort.centre) (ρZ j) x := by
  obtain ⟨hcross, hcommL, hcommR, hrightL, hrightR, hmem, hnodup, H₀, hH₀, HL₀, -, LR₀, -, ρZ, hρZ, BZ, -, hcrossZ,
    hcommZ, hrightZ, hmemZ, hnodupZ, -, hH, -, -⟩ := h
  subst hH₀
  refine ⟨ρZ, hρZ, hcross, hcommL, hcommR, fun j iL iR x => hcrossZ j (iL, iR) x,
    fun j iL iR x i => hcommZ j (iL, iR) x i, fun j c => ?_⟩
  subst hH
  obtain ⟨⟨iL, iR⟩, x⟩ := c
  exact ⟨iL, iR, x, rfl⟩

/-- **The place pair of a nonzero head cut is unique** (Lemma 15.17): two decompositions
`D^L_(i_L) D^R_(i_R) D^Z_x` of a nonzero head cut, for any actions of the centre, have the same places of the old
sorts. -/
theorem cut_places_unique (h : cell.HeadsAtOpened rfl R' X E H HL LR) (j : Fin 2) (c : H.Cut j)
    (ρZ ρZ' : ∀ j, Matrix (WordIdx X.base.letterDim (X.pairOf j))
      (((openedNewCodes Dt L).family.code (Sum.inr RNatSort.centre)).H × WordIdx X.base.letterDim (X.pairOf j)) ℂ)
    (iL iL' : Fin (X.base.slots (Sum.inl false))) (iR iR' : Fin (X.base.slots (Sum.inl true)))
    (x x' : Fin (X.base.slots (Sum.inr RNatSort.centre)))
    (hc : H.cut j c = X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl false)
            (headAction (Dt := Dt) (L := L) (copiedPt S) false j) iL *
          X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl true)
            (headAction (Dt := Dt) (L := L) (copiedPt S) true j) iR *
          X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inr RNatSort.centre) (ρZ j) x)
    (hc' : H.cut j c = X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl false)
            (headAction (Dt := Dt) (L := L) (copiedPt S) false j) iL' *
          X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl true)
            (headAction (Dt := Dt) (L := L) (copiedPt S) true j) iR' *
          X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inr RNatSort.centre) (ρZ' j) x')
    (hne : H.cut j c ≠ 0) : iL = iL' ∧ iR = iR' := by
  have hP := RNatCell.HeadsAtOpened.parts h
  obtain ⟨-, -, hcross, -⟩ := hP
  refine Fine.placeCut_places_unique
    (fun i => X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl false)
      (headAction (Dt := Dt) (L := L) (copiedPt S) false j) i)
    (fun i => X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl true)
      (headAction (Dt := Dt) (L := L) (copiedPt S) true j) i)
    (X.placeCut_orth (W := WordIdx X.base.letterDim (X.pairOf j)) (headAction_placeAction (copiedPt S) false j))
    (X.placeCut_orth (W := WordIdx X.base.letterDim (X.pairOf j)) (headAction_placeAction (copiedPt S) true j))
    (hcross j) (hc.symm.trans hc') ?_
  rw [← hc]
  exact hne

end RNatCell.HeadsAtOpened

end SymPlGH.Evaluation.Odd.Record
