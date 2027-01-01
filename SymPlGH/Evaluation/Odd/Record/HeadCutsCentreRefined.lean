module

public import SymPlGH.Evaluation.Odd.Record.HeadCutsRefineLeg
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedHeadCutsCopied
public import SymPlGH.Evaluation.Odd.Record.Cell.CellMixCopied

/-!
# Head cuts at the copied points refined by a given action of the centre (Lemma 15.17)

See Section 15.

The head cuts `H` are **refined at the copied points by the action `ρ` of the centre**
(`ExtendedReaders.HeadCuts.CentreRefinedCuts`) when `ρ` acts by places, the old cut
`K_(i_L, i_R) = D^L_(i_L) D^R_(i_R)` of the places of the two old sorts at their copied points (`headAction`) is
idempotent and commutes with the place cuts `D^Z_x` of `ρ`, and every cut of `H` is a product `K_(i_L, i_R) D^Z_x`.
The head cuts of the places of the old sorts refined by the places of the centre (`HeadCuts.ofPlaces`,
`HeadCuts.refinePlace`) are refined by their action of the centre (`HeadCuts.centreRefinedCuts_refinePlace`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd SymPlGH.Decision.Spaces
open SymPlGH.Evaluation.Odd.Codes (placeSlice)
open scoped Kronecker

variable {qP : ℕ} {Pr : Presentation qP qP} {R₀ : ResiduePalette Pr} {D : FramedProductData Pr R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}
  {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt} {Cd : (openedNewCodes Dt L).family.Coords} {k : ℕ}
  {R' : Cd.FrameResolution k} {Lt : ResolvedLetters R'.toSlotFrame (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → Bool ⊕ (openedNewCodes Dt L).τ}
  {lrd : (a : Fin (2 * period)) → Fin (Fintype.card (Cd.X (letterSort a))) →
    Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  {X : ResolvedChargedData D period R'.toSlotFrame Lt letterSort lrd}

namespace ResolvedChargedData.ExtendedReaders.HeadCuts

variable {E : X.ExtendedReaders}

/-- The old cut `K_(i_L, i_R) = D^L_(i_L) D^R_(i_R)` of the places of the two old sorts at their copied points. -/
abbrev copiedOldCut (j : Fin 2) (iL : Fin (X.base.slots (Sum.inl false))) (iR : Fin (X.base.slots (Sum.inl true))) :
    Matrix (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf j))
      (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf j)) ℂ :=
  X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl false)
      (headAction (Dt := Dt) (L := L) (copiedPt S) false j) iL *
    X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl true)
      (headAction (Dt := Dt) (L := L) (copiedPt S) true j) iR

/-- **Head cuts refined at the copied points by an action of the centre** (Lemma 15.17): `ρ` acts by places,
the old cuts are idempotent and commute with the place cuts of `ρ`, and every cut is an old cut times a place cut of
`ρ`. -/
def CentreRefinedCuts (H : E.HeadCuts)
    (ρ : ∀ j, Matrix (WordIdx X.base.letterDim (X.pairOf j))
      (((openedNewCodes Dt L).family.code (Sum.inr RNatSort.centre)).H × WordIdx X.base.letterDim (X.pairOf j)) ℂ) :
    Prop :=
  (∀ j, ((openedNewCodes Dt L).family.code (Sum.inr RNatSort.centre)).PlaceAction (ρ j)) ∧
  (∀ j iL iR, copiedOldCut (X := X) j iL iR * copiedOldCut j iL iR = copiedOldCut j iL iR) ∧
  (∀ j iL iR x, copiedOldCut (X := X) j iL iR *
      X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inr RNatSort.centre) (ρ j) x =
    X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inr RNatSort.centre) (ρ j) x *
      copiedOldCut j iL iR) ∧
  ∀ j (c : H.Cut j), ∃ iL iR x, H.cut j c = copiedOldCut (X := X) j iL iR *
    X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inr RNatSort.centre) (ρ j) x

/-- **The head cuts of the places of the old sorts at their copied points refined by the places of the centre are
refined by their action of the centre.** -/
theorem centreRefinedCuts_refinePlace
    (hcross : ∀ j iL iR,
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
          (1 : Matrix (Fin k) (Fin k) ℂ)))
    (hrightR : ∀ j iR, actionReader (Y := WordIdx X.base.letterDim (X.pairOf j)) R'.toSlotFrame.mul
          (R'.copyImage (Sum.inl true) iR)
          (fun h => (placeSlice (headAction (Dt := Dt) (L := L) (copiedPt S) true j) h)ᴴ) *
        rightActThrough R'.toSlotFrame.mul (X.pairPass j)ᴴ =
      rightActThrough R'.toSlotFrame.mul (X.pairPass j)ᴴ *
        (actionReader (Y := WordIdx X.base.letterDim (X.pairOf j)) R'.toSlotFrame.mul
          (R'.copyImage (Sum.inl true) iR)
          (fun h => (placeSlice (headAction (Dt := Dt) (L := L) (copiedPt S) true j) h)ᴴ) ⊗ₖ
          (1 : Matrix (Fin k) (Fin k) ℂ)))
    (hmem : ∀ j iL iR p q,
      (X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl false)
          (headAction (Dt := Dt) (L := L) (copiedPt S) false j) iL *
        X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl true)
          (headAction (Dt := Dt) (L := L) (copiedPt S) true j) iR) p q ∈ X.L.complexEmbedding.range)
    (H₀ : E.HeadCuts) (e1 : H₀ = HeadCuts.ofPlaces E (Sum.inl false) (Sum.inl true)
        (fun j => headAction (Dt := Dt) (L := L) (copiedPt S) false j)
        (fun j => headAction (Dt := Dt) (L := L) (copiedPt S) true j)
        (fun j => headAction_placeAction (copiedPt S) false j) (fun j => headAction_placeAction (copiedPt S) true j)
        hcross hcommL hcommR hrightL hrightR hmem)
    (ρZ : ∀ j, Matrix (WordIdx X.base.letterDim (X.pairOf j))
      (((openedNewCodes Dt L).family.code (Sum.inr RNatSort.centre)).H × WordIdx X.base.letterDim (X.pairOf j)) ℂ)
    (hρZ : ∀ j, ((openedNewCodes Dt L).family.code (Sum.inr RNatSort.centre)).PlaceAction (ρZ j))
    (hcrossZ : ∀ j c x, H₀.cut j c * X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inr RNatSort.centre)
          (ρZ j) x =
      X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inr RNatSort.centre) (ρZ j) x * H₀.cut j c)
    (hcommZ : ∀ j c x i, X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inr RNatSort.centre) (ρZ j) x *
        (H₀.cut j c * X.legPairReader E.srt E.rs E.img E.act j i) =
      (H₀.cut j c * X.legPairReader E.srt E.rs E.img E.act j i) *
        X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inr RNatSort.centre) (ρZ j) x)
    (hrightZ : ∀ j x, actionReader (Y := WordIdx X.base.letterDim (X.pairOf j)) R'.toSlotFrame.mul
          (R'.copyImage (Sum.inr RNatSort.centre) x)
          (fun h => (placeSlice (ρZ j) h)ᴴ) * rightActThrough R'.toSlotFrame.mul (X.pairPass j)ᴴ =
      rightActThrough R'.toSlotFrame.mul (X.pairPass j)ᴴ *
        (actionReader (Y := WordIdx X.base.letterDim (X.pairOf j)) R'.toSlotFrame.mul
          (R'.copyImage (Sum.inr RNatSort.centre) x)
          (fun h => (placeSlice (ρZ j) h)ᴴ) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)))
    (hmemZ : ∀ j c x p q,
      (H₀.cut j c * X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inr RNatSort.centre)
          (ρZ j) x) p q ∈ X.L.complexEmbedding.range) :
    (H₀.refinePlace (Sum.inr RNatSort.centre) ρZ hρZ hcrossZ hcommZ hrightZ hmemZ).CentreRefinedCuts ρZ := by
  subst e1
  refine ⟨hρZ, fun j iL iR => ?_, fun j iL iR x => hcrossZ j (iL, iR) x, fun j c => ⟨c.1.1, c.1.2, c.2, rfl⟩⟩
  have e := (HeadCuts.ofPlaces E (Sum.inl false) (Sum.inl true)
    (fun j => headAction (Dt := Dt) (L := L) (copiedPt S) false j)
    (fun j => headAction (Dt := Dt) (L := L) (copiedPt S) true j)
    (fun j => headAction_placeAction (copiedPt S) false j) (fun j => headAction_placeAction (copiedPt S) true j)
    hcross hcommL hcommR hrightL hrightR hmem).orth j (iL, iR) (iL, iR)
  exact e.trans (ite_eq_left rfl)

end ResolvedChargedData.ExtendedReaders.HeadCuts

end SymPlGH.Evaluation.Odd.Record
