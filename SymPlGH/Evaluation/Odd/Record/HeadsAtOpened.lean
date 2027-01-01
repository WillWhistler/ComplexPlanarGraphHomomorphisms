module

public import SymPlGH.Evaluation.Odd.Record.RefinedExtended
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedHeadCutsCopied
public import SymPlGH.Evaluation.Odd.Record.Cell.CellMixCopied
public import SymPlGH.Evaluation.Odd.Record.R.RNatCell
public import SymPlGH.Evaluation.Odd.Record.HeadCutsRefineLeg
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The head cuts at the copied points of the two old codes, refined by the places of the centre, at a cell

See Section 15.

At a family of codes equal to the family of the codes realized in opened words, the head cuts of the fused pairs are
those of the places of the two old sorts `s_L = inl false`, `s_R = inl true` (`HeadCuts.ofPlaces`), for the actions of
the old codes at their copied points (`ResolvedChargedData.headAction`: the blocks `B_(r_o p)` of the passage of the
old code through the head letter, Lemma 15.17), refined by the places of the centre (`HeadCuts.refinePlace` at
`inr centre`) for an action `ρ_Z` of the code of the centre on the pair words: over each pair of old places lie `s`
centre points (Lemma 15.17), so the pieces are the triples `(i_L, i_R, x)` with central idempotent
`D^L_(i_L) D^R_(i_R) D^Z_x`. The cuts are read on the slots of the three places (`HeadCuts.refinePlaceLegs` over
`HeadCuts.placesLegs`) by the place cuts (`HeadCuts.refinePlaceReads` over `HeadCuts.placesLegReads`), and the adjoint
slices of `ρ_Z` have an actual coaction from the pin chart of the pair to the range chart of the code of the centre
and the pin chart, as the readers of Lemma 15.17 (`RNatCell.HeadsAtOpened`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
  SymPlGH.Decision.Spaces Word
open ResolvedChargedData ResolvedChargedData.ExtendedReaders
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

open scoped Notation.Lp Notation.cw

/-- **The head cuts at the copied points of the two old codes refined by the places of the centre**
(for Lemma 15.17): at a family of codes equal to the family of the codes realized in opened
words, the head cuts `H₀` of the places of the old sorts `s_L = inl false`, `s_R = inl true` for the actions of the old
codes at their copied points (`HeadCuts.ofPlaces` with `headAction`), with the legs of the places
(`HeadCuts.placesLegs`) read by the place cuts (`HeadCuts.placesLegReads`), refined by the places of the centre for an
action `ρ_Z` of the code of the centre on the head letter of the pair words, beside the identity on the second
letter (`HeadCuts.refinePlace`, `HeadCuts.refinePlaceLegs`,
`HeadCuts.refinePlaceReads`) whose place cuts commute with those of `H₀`, with the old pieces `E_c Θ_i` of the
readers of the fused letters and with the right action, the products in the record field, the three sorts distinct from the sorts of the fused letters,
and the coaction of the adjoint slices of `ρ_Z` actual. -/
def RNatCell.HeadsAtOpened (_cell : RNatCell S C finite) {N : FrobNewCodes S} {Dt : RNatSort → OpenedCode S}
    {L : CrossLaws Dt} (e : N = openedNewCodes Dt L) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
    (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
      (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
    (E : X.ExtendedReaders) (H : E.HeadCuts) (HL : H.Legs) (LR : H.LegReads HL) : Prop := by
  subst e
  exact ∃ (hcross : ∀ j iL iR,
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
    (H₀ : E.HeadCuts) (_ : H₀ = HeadCuts.ofPlaces E (Sum.inl false) (Sum.inl true)
        (fun j => headAction (Dt := Dt) (L := L) (copiedPt S) false j)
        (fun j => headAction (Dt := Dt) (L := L) (copiedPt S) true j)
        (fun j => headAction_placeAction (copiedPt S) false j) (fun j => headAction_placeAction (copiedPt S) true j)
        hcross hcommL hcommR hrightL hrightR hmem)
    (HL₀ : H₀.Legs) (_ : HEq HL₀ (HeadCuts.placesLegs E (Sum.inl false) (Sum.inl true)
        (fun j => headAction (Dt := Dt) (L := L) (copiedPt S) false j)
        (fun j => headAction (Dt := Dt) (L := L) (copiedPt S) true j)
        (fun j => headAction_placeAction (copiedPt S) false j) (fun j => headAction_placeAction (copiedPt S) true j)
        hcross hcommL hcommR hrightL hrightR hmem hnodup))
    (LR₀ : H₀.LegReads HL₀) (_ : HEq LR₀ (HeadCuts.placesLegReads E (Sum.inl false) (Sum.inl true)
        (fun j => headAction (Dt := Dt) (L := L) (copiedPt S) false j)
        (fun j => headAction (Dt := Dt) (L := L) (copiedPt S) true j)
        (fun j => headAction_placeAction (copiedPt S) false j) (fun j => headAction_placeAction (copiedPt S) true j)
        hcross hcommL hcommR hrightL hrightR hmem hnodup))
    (ρZ : ∀ j, Matrix (WordIdx X.base.letterDim (X.pairOf j))
      (((openedNewCodes Dt L).family.code (Sum.inr RNatSort.centre)).H × WordIdx X.base.letterDim (X.pairOf j)) ℂ)
    (hρZ : ∀ j, ((openedNewCodes Dt L).family.code (Sum.inr RNatSort.centre)).PlaceAction (ρZ j))
    (BZ : ∀ j, ((openedNewCodes Dt L).family.code (Sum.inr RNatSort.centre)).H → Matrix (Fin q) (Fin q) ℂ)
    (_ : ∀ j h, placeSlice (ρZ j) h = BZ j h ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ))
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
    (_ : ∀ j, (fun (cy : ((openedNewCodes Dt L).family.code (Sum.inr RNatSort.centre)).H ×
        WordIdx (fun _ : Fin (Charged.dLetters period) => q) (chargedPair period j)) y =>
          (placeSlice (ρZ j) cy.1)ᴴ cy.2 y) ∈ (Lp).currentCodeMapBank (shores (cw (chargedPair period j)))
      (Fin.append (shores (openedKeptWord D period (Dt RNatSort.centre).word)) (shores (cw (chargedPair period j))))
      (currents (cw (chargedPair period j)))
      (Fin.append (currents (openedKeptWord D period (Dt RNatSort.centre).word)) (currents (cw (chargedPair period j))))
      (pairPinChart D period j)
      (orderedProductChart (openedKeptChart S (Dt RNatSort.centre).word * (Dt RNatSort.centre).emb)
        (pairPinChart D period j))),
    H = H₀.refinePlace (Sum.inr RNatSort.centre) ρZ hρZ hcrossZ hcommZ hrightZ hmemZ ∧
      HEq HL (HeadCuts.refinePlaceLegs (hρZ := hρZ) (hcross := hcrossZ) (hcomm := hcommZ) (hright := hrightZ)
        (hmem := hmemZ) HL₀ hnodupZ) ∧
      HEq LR (HeadCuts.refinePlaceReads (hρZ := hρZ) (hcross := hcrossZ) (hcomm := hcommZ) (hright := hrightZ)
        (hmem := hmemZ) HL₀ hnodupZ LR₀)

end SymPlGH.Evaluation.Odd.Record
