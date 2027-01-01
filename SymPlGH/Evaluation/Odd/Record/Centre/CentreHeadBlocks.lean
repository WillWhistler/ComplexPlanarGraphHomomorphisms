module

public import SymPlGH.Evaluation.Odd.Record.HeadsAtOpenedReads
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The action of the centre on the head letter: naturality, crossing with the head cuts, actuality

Lemma 15.17 (reading the diagonal at the common reference: the inclusion from the whole
centre code into the vacuum is natural by Section 15, `r_(B,S)(j_i ⊗ 1_S) = 1_S ⊗ ĵ_i`; an old passage can move
points), Lemma 15.17 (the reader and its adjoint are actual), Lemmas 15.17 and 13.19.

An action `ρ_Z` of the code of the centre on the pair word of a fused letter acting on the head letter only,
`ρ_(Z, h) = B_h ⊗ 1`, whose blocks `B_h` on the head letter are natural for the passage of every code through the head
letter:

* its slices are natural for the passage of every code through the pair (`centreSlices_natural`), so its place cuts
  are right linear (`centreCut_right_of_head`, and at the pair passage of a resolved charged datum
  `centreCut_right_pairPass`);
* naturality for the passage of an old code, read at its copied point, is the crossing of the head blocks with the
  blocks of the centre, `B^o_c B_x = Σ_(u, r) T_((u, r), (c, x)) B_u B^o_r` (`headAction_cross_centre`), so the place
  cuts of the centre commute with the head cuts of the old codes (`centreCut_comm_headCut_of_head`) and with the head
  cuts of the two places (`centreCut_comm_placesCut`);
* when the coaction of the adjoint blocks on the head letter is actual, the coaction of the adjoint slices on the pair
  word is actual (`FrobNewCodes.Placement.centreActualAdj_of_head`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Decision.Spaces Word SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

variable {qP : ℕ} {Pr : Presentation qP qP} {R₀ : ResiduePalette Pr} {D : FramedProductData Pr R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}
  {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt}

open scoped Notation.Lp Notation.cw

namespace ResolvedChargedData

section Slices

variable {ρZ : ∀ j, Matrix (WordIdx (fun _ : Fin (Charged.dLetters period) => qP) (chargedPair period j))
    (((openedNewCodes Dt L).family.code (Sum.inr RNatSort.centre)).H ×
      WordIdx (fun _ : Fin (Charged.dLetters period) => qP) (chargedPair period j)) ℂ}
  {BZ : Fin 2 → ((openedNewCodes Dt L).family.code (Sum.inr RNatSort.centre)).H → Matrix (Fin qP) (Fin qP) ℂ}
  (hslice : ∀ j h, placeSlice (ρZ j) h = BZ j h ⊗ₖ (1 : Matrix (Fin qP × Unit) (Fin qP × Unit) ℂ))
  (hnatB : ∀ j t, PassReaderNatural
    ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass t)
    ((openedNewCodes Dt L).family.T t (Sum.inr RNatSort.centre)) (BZ j))

include hslice hnatB in
/-- **The slices of the action of the centre are natural for the passage of every code through the
pair** (Lemma 15.17): the blocks on the head letter are natural for the passage through the head letter. -/
theorem centreSlices_natural (j : Fin 2) (t : Bool ⊕ (openedNewCodes Dt L).τ) :
    PassReaderNatural ((frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass t)
      ((openedNewCodes Dt L).family.T t (Sum.inr RNatSort.centre)) (placeSlice (ρZ j)) := by
  have h2 := passReaderNatural_successive_kronecker_one (hnatB j t)
    (B := ((chargedSel period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' (Charged.chargeOf period
      (Charged.dletter period (decide (j = 1)) (ExpansionTable.pairDegV period (decide (j = 1)))))).tensor
      (FrobCodeFamily.Carrier.unitC (openedNewCodes Dt L).family)).pass t)
  have e : placeSlice (ρZ j) = fun x => BZ j x ⊗ₖ (1 : Matrix (Fin qP × Unit) (Fin qP × Unit) ℂ) :=
    funext fun x => hslice j x
  rw [e]
  exact h2

variable {Cd : (openedNewCodes Dt L).family.Coords} {k : ℕ} (R' : Cd.FrameResolution k)

include hslice hnatB in
/-- **The place cuts of the centre are right linear** (Lemma 15.17). -/
theorem centreCut_right_of_head
    (hρZ : ∀ j, ((openedNewCodes Dt L).family.code (Sum.inr RNatSort.centre)).PlaceAction (ρZ j)) (j : Fin 2)
    (i : Fin (Fintype.card (Cd.X (Sum.inr RNatSort.centre)))) :
    actionReader R'.toSlotFrame.mul (R'.copyImage (Sum.inr RNatSort.centre) i)
        (fun h => (placeSlice (ρZ j) h)ᴴ) *
        rightActThrough R'.toSlotFrame.mul
          (R'.carrierPass (frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j))ᴴ =
      rightActThrough R'.toSlotFrame.mul
          (R'.carrierPass (frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j))ᴴ *
        (actionReader R'.toSlotFrame.mul (R'.copyImage (Sum.inr RNatSort.centre) i)
          (fun h => (placeSlice (ρZ j) h)ᴴ) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) :=
  R'.actionReader_copyImage_right (hρZ j)
    (frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j)
    (fun t => centreSlices_natural hslice hnatB j t) i

variable (r : ∀ s, S.outer.X s)

include hslice hnatB in
/-- **The head blocks cross the blocks of the centre by the crossing of the two codes** (for Lemma 15.17):
the naturality of the blocks of the centre for the passage of an old code, read at its copied point,
`B^o_c σ_x = Σ_(u, r) T_((u, r), (c, x)) σ_u B^o_r`. -/
theorem headAction_cross_centre (o : Bool) (j : Fin 2) (c : ((openedNewCodes Dt L).family.code (Sum.inl o)).H)
    (x : ((openedNewCodes Dt L).family.code (Sum.inr RNatSort.centre)).H) :
    placeSlice (headAction (Dt := Dt) (L := L) r o j) c * placeSlice (ρZ j) x =
      ∑ ur : ((openedNewCodes Dt L).family.code (Sum.inr RNatSort.centre)).H ×
          ((openedNewCodes Dt L).family.code (Sum.inl o)).H,
        (openedNewCodes Dt L).family.T (Sum.inl o) (Sum.inr RNatSort.centre) ur (c, x) •
          (placeSlice (ρZ j) ur.1 * placeSlice (headAction (Dt := Dt) (L := L) r o j) ur.2) := by
  have h := kronecker_one_cross_form (Z := Fin qP × Unit)
    ((openedNewCodes Dt L).family.T (Sum.inl o) (Sum.inr RNatSort.centre))
    (passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass
      (Sum.inl o)) (r o)) (BZ j)
    (fun c x => by
      rw [hnatB j (Sum.inl o) (r o) c x, Fintype.sum_prod_type, Finset.sum_comm]
      rfl) c x
  have e : placeSlice (headAction (Dt := Dt) (L := L) r o j) = fun p =>
      passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass (Sum.inl o))
        (r o) p ⊗ₖ (1 : Matrix (Fin qP × Unit) (Fin qP × Unit) ℂ) :=
    funext fun p => placeSlice_copyRowAction _ _ _
  rw [e, hslice]
  refine h.trans (Finset.sum_congr rfl fun ur _ => ?_)
  rw [hslice]

include hslice hnatB in
/-- **The place cuts of the centre commute with the head cuts of an old code at its copied point** (for Lemma 15.17). -/
theorem centreCut_comm_headCut_of_head (o : Bool) (j : Fin 2) (iO : Fin (Fintype.card (Cd.X (Sum.inl o))))
    (x : Fin (Fintype.card (Cd.X (Sum.inr RNatSort.centre)))) :
    actionReader R'.toSlotFrame.mul (R'.copyImage (Sum.inl o) iO)
        (fun h => (placeSlice (headAction (Dt := Dt) (L := L) r o j) h)ᴴ) *
      actionReader R'.toSlotFrame.mul (R'.copyImage (Sum.inr RNatSort.centre) x)
        (fun h => (placeSlice (ρZ j) h)ᴴ) =
    actionReader R'.toSlotFrame.mul (R'.copyImage (Sum.inr RNatSort.centre) x)
        (fun h => (placeSlice (ρZ j) h)ᴴ) *
      actionReader R'.toSlotFrame.mul (R'.copyImage (Sum.inl o) iO)
        (fun h => (placeSlice (headAction (Dt := Dt) (L := L) r o j) h)ᴴ) :=
  (R'.actionReader_copyImage_comm (Sum.inl o) (Sum.inr RNatSort.centre) iO x
    (placeSlice (headAction (Dt := Dt) (L := L) r o j)) (placeSlice (ρZ j))
    (headAction_cross_centre hslice hnatB r o j)).symm

end Slices

end ResolvedChargedData

section Cuts

variable {Cd : (openedNewCodes Dt L).family.Coords} {k' : ℕ} {R' : Cd.FrameResolution k'}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
    (openedNewCodes Dt L).letterSort
    (pointReaders R'.toSlotFrame ((openedNewCodes Dt L).points R') ((openedNewCodes Dt L).readers R')))
  {ρZ : ∀ j, Matrix (WordIdx X.base.letterDim (X.pairOf j))
    (((openedNewCodes Dt L).family.code (Sum.inr RNatSort.centre)).H × WordIdx X.base.letterDim (X.pairOf j)) ℂ}
  {BZ : Fin 2 → ((openedNewCodes Dt L).family.code (Sum.inr RNatSort.centre)).H → Matrix (Fin qP) (Fin qP) ℂ}
  (hslice : ∀ j h, placeSlice (ρZ j) h = BZ j h ⊗ₖ (1 : Matrix (Fin qP × Unit) (Fin qP × Unit) ℂ))
  (hnatB : ∀ j t, PassReaderNatural
    ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass t)
    ((openedNewCodes Dt L).family.T t (Sum.inr RNatSort.centre)) (BZ j))

include hslice hnatB in
/-- **The place cuts of the centre are right linear for the pair passage of a resolved charged datum** (the `hright`
of `HeadCuts.refinePlace`). -/
theorem ResolvedChargedData.centreCut_right_pairPass
    (hρZ : ∀ j, ((openedNewCodes Dt L).family.code (Sum.inr RNatSort.centre)).PlaceAction (ρZ j))
    (hpass : ∀ a, X.pairPass a =
      R'.carrierPass (frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' a)) (j : Fin 2)
    (x : Fin (Fintype.card (Cd.X (Sum.inr RNatSort.centre)))) :
    actionReader (Y := WordIdx X.base.letterDim (X.pairOf j)) R'.toSlotFrame.mul
        (R'.copyImage (Sum.inr RNatSort.centre) x)
        (fun h => (placeSlice (ρZ j) h)ᴴ) * rightActThrough R'.toSlotFrame.mul (X.pairPass j)ᴴ =
      rightActThrough R'.toSlotFrame.mul (X.pairPass j)ᴴ *
        (actionReader (Y := WordIdx X.base.letterDim (X.pairOf j)) R'.toSlotFrame.mul
          (R'.copyImage (Sum.inr RNatSort.centre) x)
          (fun h => (placeSlice (ρZ j) h)ᴴ) ⊗ₖ (1 : Matrix (Fin k') (Fin k') ℂ)) := by
  rw [hpass j]
  exact ResolvedChargedData.centreCut_right_of_head (ρZ := ρZ) hslice hnatB R' hρZ j x

include hslice hnatB in
/-- **The place cuts of the centre commute with the head cuts of the two places of the old codes** at their copied
points (the `hcross` of `HeadCuts.refinePlace` over `HeadCuts.ofPlaces`). -/
theorem ResolvedChargedData.centreCut_comm_placesCut (r : ∀ s, S.outer.X s) (j : Fin 2)
    (c : Fin (X.base.slots (Sum.inl false)) × Fin (X.base.slots (Sum.inl true)))
    (x : Fin (X.base.slots (Sum.inr RNatSort.centre))) :
    X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl false)
          (ResolvedChargedData.headAction (Dt := Dt) (L := L) r false j) c.1 *
        X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl true)
          (ResolvedChargedData.headAction (Dt := Dt) (L := L) r true j) c.2 *
      X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inr RNatSort.centre) (ρZ j) x =
    X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inr RNatSort.centre) (ρZ j) x *
      (X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl false)
          (ResolvedChargedData.headAction (Dt := Dt) (L := L) r false j) c.1 *
        X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl true)
          (ResolvedChargedData.headAction (Dt := Dt) (L := L) r true j) c.2) := by
  have hL : X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl false)
        (ResolvedChargedData.headAction (Dt := Dt) (L := L) r false j) c.1 *
      X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inr RNatSort.centre) (ρZ j) x =
    X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inr RNatSort.centre) (ρZ j) x *
      X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl false)
        (ResolvedChargedData.headAction (Dt := Dt) (L := L) r false j) c.1 :=
    ResolvedChargedData.centreCut_comm_headCut_of_head (ρZ := ρZ) hslice hnatB R' r false j c.1 x
  have hR : X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl true)
        (ResolvedChargedData.headAction (Dt := Dt) (L := L) r true j) c.2 *
      X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inr RNatSort.centre) (ρZ j) x =
    X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inr RNatSort.centre) (ρZ j) x *
      X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl true)
        (ResolvedChargedData.headAction (Dt := Dt) (L := L) r true j) c.2 :=
    ResolvedChargedData.centreCut_comm_headCut_of_head (ρZ := ρZ) hslice hnatB R' r true j c.2 x
  rw [Matrix.mul_assoc, hR, ← Matrix.mul_assoc, hL, Matrix.mul_assoc]

end Cuts

section Actual

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}
  {Y : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ Y.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ Y.palette.rightOrder}
  {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt} (Np : (openedNewCodes Dt L).Placement)
  (xfer : FineToLocal D period Y hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (C : FramedCyclicPresentation D period) (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))

set_option hygiene false in
local notation "Lq" => FramedCyclicPresentation.localPalette D period

end Actual

end SymPlGH.Evaluation.Odd.Record
