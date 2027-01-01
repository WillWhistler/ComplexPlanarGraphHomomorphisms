module

public import SymPlGH.Evaluation.Odd.Record.Centre.CentreControlledMarginal
public import SymPlGH.Evaluation.Odd.Record.HeadCutsRangeComm
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreHeadPinProducts
public import SymPlGH.Evaluation.Odd.Record.CompositeSplitHeads
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreHostBridges
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCarriedMask
public import SymPlGH.Evaluation.Odd.Record.Centre.Notation
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The centre cut commutes with the old three-place pieces at the cell, from the controlled first marginal
Lemma 15.17

Lemma 15.17.

The head pin block `Q_p` of a fused letter is the product of the copied-row blocks of the two old codes through its
head letter, so `Q_p ⊗ 1 = q^L_(p_L) q^R_(p_R)` with `q^o` the slices of the actions of the old codes at their copied
points (`RNatCell.headPinBlock_kron_eq`). The controlled first marginal (1A) of the action of the centre
(`RNatCell.CentreControlledMarginal`) is then the expansion of each slice of the centre in the products
`p_a q^L_u q^R_v` of the slices of the comparison code and of the two old codes, and the place cut of the centre
commutes with every old piece `D^L_(i_L) D^R_(i_R) Θ_i` (`RNatCell.centreCut_comm_piece_of_marginal`, by
`ResolvedChargedData.placeCut_comm_piece_of_marginal`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record SymPlGH.Decision.Spaces Word
  SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  {Dt : RNatSort → OpenedCode S} (L : CrossLaws Dt)

/-- **The head pin block is the product of the slices of the old codes at their copied points** (for
Lemma 15.17): `Q_p ⊗ 1 = q^L_(p_L) q^R_(p_R)` on the pair word of either fused letter. -/
theorem headPinBlock_kron_eq (M : pair.ShoreMatrices C finite S.charts)
    (hV : ∀ t m, (Dt t).passV m = restrictProbePassage (srcMat D m) ((Dt t).passW m)) (j : Fin 2)
    (p : oneSlotPt S) :
    headPinBlock Y j p ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ) =
      placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) false j) p.1 *
        placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) true j) p.2 := by
  have eo : ∀ (o : Bool) h, placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) o j) h =
      passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass
        (Sum.inl o)) (copiedPt S o) h ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ) :=
    fun o h => placeSlice_copyRowAction _ _ _
  rw [eo false p.1, eo true p.2, ← mul_kronecker_mul, Matrix.one_mul]
  congr 1
  match j with
  | 0 => exact headBlocks_prod_zero L Y p
  | 1 => exact headBlocks_prod_one L Y M hV p


open scoped Notation.HA Notation.ZA

set_option hygiene false in
local notation "DLc" iL:max => X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl false) (HA false j) iL

set_option hygiene false in
local notation "DRc" iR:max => X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl true) (HA true j) iR

set_option hygiene false in
local notation "DJc" i:max => X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inr (RNatSort.comp j))
  (J.ρ j) i

set_option hygiene false in
local notation "DZc" x:max => X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inr RNatSort.centre)
  (ZA j) x

set_option hygiene false in
local notation "RAc" => rightActThrough X.mB (X.pairPass j)ᴴ

set_option hygiene false in
local notation "IKr" => (1 : Matrix (Fin X.base.rdim) (Fin X.base.rdim) ℂ)

/-- **The place cut of the centre commutes with every old three-place piece at the cell, from the controlled first
marginal** (Lemma 15.17): for an action `A` of the coordinates of the opened
word of the centre whose host action acts by places and satisfies (1A) against the action `Act` of the comparison
code (`hmarg`, `RNatCell.CentreControlledMarginal`), with readers `J` of that action, the place cuts of the old codes
at their copied points commuting with each other and with the readers, and all four place cuts passing the right
action through the inverse pair passage (unitary, with unitary frame swap), the place cut `D^Z_x` of the centre
commutes with `D^L_(i_L) D^R_(i_R) Θ_i`. -/
theorem centreCut_comm_piece_of_marginal (M : pair.ShoreMatrices C finite S.charts)
    (hV : ∀ t m, (Dt t).passV m = restrictProbePassage (srcMat D m) ((Dt t).passW m))
    {Cd : (openedNewCodes Dt L).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
    (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
      (openedNewCodes Dt L).letterSort
      (pointReaders R'.toSlotFrame ((openedNewCodes Dt L).points R') ((openedNewCodes Dt L).readers R')))
    (J : OpenedCompReaders Dt L R')
    (Act : ∀ j, openedIdx S (Dt (RNatSort.comp j)).word → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ)
    (hρ : J.ρ = openedPointAction Dt L Act)
    (A : Fin 2 → openedIdx S (Dt RNatSort.centre).word → Matrix (Fin q) (Fin q) ℂ)
    (hρZ : ∀ j, ((openedNewCodes Dt L).family.code (Sum.inr RNatSort.centre)).PlaceAction (ZA j))
    (hmarg : ∀ j, Y.CentreControlledMarginal Dt L A Act j)
    (hLR : ∀ j iL iR, DLc iL * DRc iR = DRc iR * DLc iL)
    (hLJ : ∀ j iL i, DLc iL * DJc i = DJc i * DLc iL)
    (hRJ : ∀ j iR i, DRc iR * DJc i = DJc i * DRc iR)
    (hpu : ∀ j, (X.pairPass j)ᴴ * X.pairPass j = 1)
    (hsw : ∀ j, frameSwap (X.pairPass j) * (frameSwap (X.pairPass j))ᴴ = 1)
    (hrL : ∀ j iL, DLc iL * RAc =
        RAc * (DLc iL ⊗ₖ IKr))
    (hrR : ∀ j iR, DRc iR * RAc =
        RAc * (DRc iR ⊗ₖ IKr))
    (hrJ : ∀ j i, DJc i * RAc =
        RAc * (DJc i ⊗ₖ IKr))
    (hr_z : ∀ j x, DZc x * RAc =
        RAc * (DZc x ⊗ₖ IKr)) :
    ∀ j x iL iR i, DZc x * (DLc iL * DRc iR * DJc i) = (DLc iL * DRc iR * DJc i) * DZc x := by
  intro j x iL iR i
  obtain ⟨F, hF⟩ := hmarg j
  refine ResolvedChargedData.placeCut_comm_piece_of_marginal X (Sum.inl false) (Sum.inl true)
    (Sum.inr (RNatSort.comp j)) (Sum.inr RNatSort.centre) (HA false j) (HA true j) (J.ρ j) (ZA j)
    (ResolvedChargedData.headAction_placeAction (copiedPt S) false j)
    (ResolvedChargedData.headAction_placeAction (copiedPt S) true j) (J.hρ j) (hρZ j) iL iR i x
    (hLR j iL iR) (hLJ j iL i) (hRJ j iR i) (X.pairPass j) (hpu j) (hsw j) (hrL j iL) (hrR j iR) (hrJ j i)
    (hr_z j x) F fun z => ?_
  rw [hF z]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [headPinBlock_kron_eq Y L M hV j t.2, hρ]
  rfl

set_option hygiene false in
local notation "EXc" => X.extendedReadersOfOpened J hmem hright

set_option hygiene false in
local notation "ΘX" i:max => X.legPairReader (EXc).srt (EXc).rs (EXc).img (EXc).act j i

/-- **The place cut of the centre commutes with every old piece of the head cuts at the copied points, from the
controlled first marginal** (Lemma 15.17): at a cell, for readers `J` of the
scaled legs of the chart of the host letters and an action `A` of the coordinates of the opened word of the centre,
natural for the pair passages, acting by places and satisfying (1A) against the scaled legs (`hmarg`), the place cut
`D^Z_x` of the host action of `A` commutes with `D^L_(i_L) D^R_(i_R) Θ_i`: the input `hcommZ` of
`HeadCuts.refinePlace` at the head cuts of the copied points, and `RNatCell.CentreCutsTurnedComm` for the turned
action. -/
theorem centreCut_comm_pieces_of_marginal (M : pair.ShoreMatrices C finite S.charts)
    (hV : ∀ t m, (Dt t).passV m = restrictProbePassage (srcMat D m) ((Dt t).passW m))
    {Cd : (openedNewCodes Dt L).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
    (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
      (openedNewCodes Dt L).letterSort
      (pointReaders R'.toSlotFrame ((openedNewCodes Dt L).points R') ((openedNewCodes Dt L).readers R')))
    (J : OpenedCompReaders Dt L R')
    (hmem : ∀ j (i : Fin (X.base.slots ((ResolvedChargedData.srtJ (L := L)) j))) p q,
      X.openedReaderJ J j i p q ∈ X.L.complexEmbedding.range)
    (hright : X.ActionReadersRight (ResolvedChargedData.srtJ (L := L)) (Λ := ResolvedChargedData.ΛJ (L := L))
      X.imgJ (X.actJ J))
    (hflip : ∀ t o x, passageBlock (oldMix S (Dt t).code (Dt t).word (Dt t).emb o) x (copiedPt S o) =
      if x = copiedPt S o then 1 else 0)
    (hw : ∀ j, (Dt (RNatSort.comp j)).word =
      Y.keptWord ((Y.jRealWord ⊗ Y.jRealWord) ⊗ (Y.jRealWord ⊗ Y.jRealWord))) (c : ℂ)
    (hρ : J.ρ = openedPointAction Dt L (fun j x => c • Y.cellLegsAct Dt Y.jHostChartW hw j x))
    (A : Fin 2 → openedIdx S (Dt RNatSort.centre).word → Matrix (Fin q) (Fin q) ℂ)
    (hActZ : ∀ j t, PassReaderNatural
      ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass t)
      ((openedCodeOpening Dt L RNatSort.centre).cable t) (A j))
    (hρZ : ∀ j, ((openedNewCodes Dt L).family.code (Sum.inr RNatSort.centre)).PlaceAction (ZA j))
    (hmarg : ∀ j, Y.CentreControlledMarginal Dt L A (fun j x => c • Y.cellLegsAct Dt Y.jHostChartW hw j x) j) :
    ∀ j x iL iR i, DZc x * (DLc iL * DRc iR * ΘX i) = (DLc iL * DRc iR * ΘX i) * DZc x := by
  have hpassX : ∀ a, X.pairPass a =
      R'.carrierPass (frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' a) := fun a =>
    ResolvedChargedData.pairPass_carrier (V := (openedNewCodes Dt L).V') (W := (openedNewCodes Dt L).W') X a
  have hu : ∀ a, (X.pairPass a)ᴴ * X.pairPass a = 1 := fun a => by
    rw [hpassX a]
    exact (R'.carrierPass_unitary _).1
  have hsw : ∀ a, frameSwap (X.pairPass a) * (frameSwap (X.pairPass a))ᴴ = 1 := fun a =>
    cellPairPass_frameSwap_unitary finite R' X a
  have hc_l := Y.splitHeads_commL L R' X J hmem hright hflip hw c hρ hV
  have hcR := Y.splitHeads_commR L R' X J hmem hright hflip hw c hρ hV
  have h := Y.centreCut_comm_piece_of_marginal L M hV R' X J
    (fun j x => c • Y.cellLegsAct Dt Y.jHostChartW hw j x) hρ A hρZ hmarg (Y.splitHeads_cross L R' X hflip)
    (fun j iL i => hc_l j iL i) (fun j iR i => hcR j iR i) hu hsw (Y.splitHeads_rightL L R' X hflip)
    (Y.splitHeads_rightR L R' X hflip) (fun j i => hright j i)
    (fun j x => centreHost_right (hActZ := hActZ) X hρZ hpassX j x)
  exact h

end RNatCell

end SymPlGH.Evaluation.Odd.Record
