module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellHeadCutsQ
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedHeadCutsField
public import SymPlGH.Evaluation.Odd.Record.Cell.CellFrameFactsRefined
public import SymPlGH.Evaluation.Odd.Record.HeadsAtOpened
public import SymPlGH.Evaluation.Odd.Record.HeadPieceCountsOf
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreHostAction
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Assembly.Notation

/-!
# The head cuts of the scaled legs at the cell and the counts of their pieces (Section 15)

See Section 15.

For `c` times the action of the comparison codes by the legs of a chart, the head cuts of the old codes at their
copied points (`RNatCell.cellHeadCutsScaled`): the middle actions are `c` times those of the legs, which commute with
the head blocks as those of the legs do (`middleAction_smul`). They are the head cuts at the places of the two old
sorts with the legs of the places read by the place cuts, the sorts distinct from the comparison sorts
(`RNatCell.cellHeadLegsScaled`, `RNatCell.cellHeadLegReadsScaled`), and
their pieces have the dimension counts `d_B` once every piece has the traces of its supports against the block units
(`RNatCell.cellHeadPieceCounts_of_traces`). Refined by the places of an action of the centre, they are the heads of the
frame at the cell (`RNatCell.cellHeadCutsScaled_heads`, `RNatCell.HeadsAtOpened`), and the refined pieces have the
counts `d_B` once they have the traces of their supports (`RNatCell.cellHeadPieceCountsRefined_of_traces`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open scoped Kronecker

/-- **The middle action of a scaled action is the scaled middle action.** -/
theorem middleAction_smul {X H Y₁ Y₂ : Type} [Fintype X] [DecidableEq X] [Fintype H] [DecidableEq H]
    [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂] (emb : Matrix X H ℂ) (c : ℂ)
    (Act : X → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ) (x : H) :
    middleAction emb (fun w => c • Act w) x = c • middleAction emb Act x := by
  unfold middleAction
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun w _ => smul_comm _ _ _

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EActY Notation.AlphY Notation.PosEY

variable {Dt : RNatSort → OpenedCode S} (L : CrossLaws Dt) {Cd : (openedNewCodes Dt L).family.Coords} {k : ℕ}
  (R' : Cd.FrameResolution k)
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
  (hfield : ∀ z ∈ ResolvedChargedData.headCutEntriesAt (Dt := Dt) (L := L) R' (copiedPt S),
    z ∈ X.L.complexEmbedding.range)
  {H : Detectors.Alpha.AWords (LObjY)} {χ : H ⟶ cellW Y ⊗ cellWv Y}
  (hw : ∀ j, (Dt (RNatSort.comp j)).word = keptWord Y (H ⊗ H)) (c : ℂ)
  (hρ : J.ρ = openedPointAction Dt L (fun j x => c • Y.cellLegsAct Dt χ hw j x))
  (hχ : χ.hom ∈ (EActY).actual) (hzχ : (AlphY).realize χ.hom ≫ lact (PosEY) _ = (AlphY).realize χ.hom)
  (h₁ : cellWireWords Y H) (hl : (cellLegL Y χ).hom ∈ (EActY).actual)
  (hz : (AlphY).realize (cellLegL Y χ).hom ≫ lact (PosEY) _ = (AlphY).realize (cellLegL Y χ).hom)
  (hr : (cellLegR Y χ).hom ∈ (EActY).actual)
  (hV : ∀ t m, (Dt t).passV m = restrictProbePassage (srcMat D m) ((Dt t).passW m))

open scoped Notation.QmS

include hρ in
/-- The slices of the scaled legs are the passed partitions of the scaled middle actions. -/
theorem scaledLegs_hJ (j : Fin 2) (h : ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp j))).H) :
    placeSlice (J.ρ j) h = refPassedPartition
      ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass
        (Sum.inr (RNatSort.comp j))) id
      (middleAction (openedCodeOpening Dt L (RNatSort.comp j)).emb (fun x => c • Y.cellLegsAct Dt χ hw j x)) h := by
  rw [hρ]
  rfl

include hχ hzχ h₁ hl hz hr hV in
/-- The head blocks commute with the scaled middle actions of the legs. -/
theorem scaledLegs_headQ (j : Fin 2) (o : Bool) (c' : S.outer.X o)
    (l : ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp j))).H) :
    (passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass (Sum.inl o))
        (copiedPt S o) c' ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)) *
        middleAction (openedCodeOpening Dt L (RNatSort.comp j)).emb (fun x => c • Y.cellLegsAct Dt χ hw j x) l =
      middleAction (openedCodeOpening Dt L (RNatSort.comp j)).emb (fun x => c • Y.cellLegsAct Dt χ hw j x) l *
        (passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass
          (Sum.inl o)) (copiedPt S o) c' ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)) := by
  rw [middleAction_smul, Matrix.mul_smul, Matrix.smul_mul,
    cellLegs_headQ (Y := Y) L hw hχ hzχ h₁ hl hz hr hV j o c' l]

include hflip hfield hρ hχ hzχ h₁ hl hz hr hV in
/-- **The head cuts of the scaled legs at the cell** (Lemma 15.17): for `c` times the action of the
comparison codes by the legs of a chart `χ`, the head cuts `D^L_(i_L) D^R_(i_R)` of the old codes at their copied
points, at the readers of the fused letters from that action. -/
def cellHeadCutsScaled : (X.extendedReadersOfOpened J hmem hright).HeadCuts :=
  ResolvedChargedData.ExtendedReaders.HeadCuts.ofCopied R' (copiedPt S) (copiedPt_flips Y.M) hflip X J hmem hright
    (fun a => ResolvedChargedData.pairPass_carrier (V := (openedNewCodes Dt L).V') (W := (openedNewCodes Dt L).W') X a)
    QmS (Y.scaledLegs_hJ L R' J hw c hρ) (Y.scaledLegs_headQ L hw c hχ hzχ h₁ hl hz hr hV)
    (fun j iL iR p q => ResolvedChargedData.headCut_mem_range_of_at R' (copiedPt S) X hfield j iL iR p q)

/-- The old sorts and a comparison sort are distinct. -/
theorem srtJ_old_nodup (j : Fin 2) :
    [(ResolvedChargedData.srtJ (L := L)) j, (Sum.inl false : Bool ⊕ (openedNewCodes Dt L).τ), Sum.inl true].Nodup := by
  simp [ResolvedChargedData.srtJ]

include hflip hfield hρ hχ hzχ h₁ hl hz hr hV in
/-- **The legs of the places of the head cuts of the scaled legs** (the legs `[s_L, s_R]` of the old sorts). -/
def cellHeadLegsScaled :
    (Y.cellHeadCutsScaled L R' X J hmem hright hflip hfield hw c hρ hχ hzχ h₁ hl hz hr hV).Legs :=
  ResolvedChargedData.ExtendedReaders.HeadCuts.placesLegs (X.extendedReadersOfOpened J hmem hright)
    (Sum.inl false) (Sum.inl true)
    (fun j => ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) false j)
    (fun j => ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) true j)
    (fun j => ResolvedChargedData.headAction_placeAction (copiedPt S) false j)
    (fun j => ResolvedChargedData.headAction_placeAction (copiedPt S) true j)
    (fun j iL iR => ResolvedChargedData.headCut_comm_headCut R' (copiedPt S) (copiedPt_flips Y.M) hflip j iL iR)
    (fun j iL i => ResolvedChargedData.headCut_comm_opened R' (copiedPt S) (copiedPt_flips Y.M) hflip J QmS
      (Y.scaledLegs_hJ L R' J hw c hρ) (Y.scaledLegs_headQ L hw c hχ hzχ h₁ hl hz hr hV) false j iL i)
    (fun j iR i => ResolvedChargedData.headCut_comm_opened R' (copiedPt S) (copiedPt_flips Y.M) hflip J QmS
      (Y.scaledLegs_hJ L R' J hw c hρ) (Y.scaledLegs_headQ L hw c hχ hzχ h₁ hl hz hr hV) true j iR i)
    (fun j iL => by
      rw [ResolvedChargedData.pairPass_carrier (V := (openedNewCodes Dt L).V') (W := (openedNewCodes Dt L).W') X j]
      exact ResolvedChargedData.headCut_right R' (copiedPt S) (copiedPt_flips Y.M) hflip false j iL)
    (fun j iR => by
      rw [ResolvedChargedData.pairPass_carrier (V := (openedNewCodes Dt L).V') (W := (openedNewCodes Dt L).W') X j]
      exact ResolvedChargedData.headCut_right R' (copiedPt S) (copiedPt_flips Y.M) hflip true j iR)
    (fun j iL iR p q => ResolvedChargedData.headCut_mem_range_of_at R' (copiedPt S) X hfield j iL iR p q)
    (srtJ_old_nodup L)

include hflip hfield hρ hχ hzχ h₁ hl hz hr hV in
/-- **The head cuts of the scaled legs read on the legs of their places** by the place cuts. -/
def cellHeadLegReadsScaled :
    (Y.cellHeadCutsScaled L R' X J hmem hright hflip hfield hw c hρ hχ hzχ h₁ hl hz hr hV).LegReads
      (Y.cellHeadLegsScaled L R' X J hmem hright hflip hfield hw c hρ hχ hzχ h₁ hl hz hr hV) :=
  ResolvedChargedData.ExtendedReaders.HeadCuts.placesLegReads (X.extendedReadersOfOpened J hmem hright)
    (Sum.inl false) (Sum.inl true)
    (fun j => ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) false j)
    (fun j => ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) true j)
    (fun j => ResolvedChargedData.headAction_placeAction (copiedPt S) false j)
    (fun j => ResolvedChargedData.headAction_placeAction (copiedPt S) true j)
    (fun j iL iR => ResolvedChargedData.headCut_comm_headCut R' (copiedPt S) (copiedPt_flips Y.M) hflip j iL iR)
    (fun j iL i => ResolvedChargedData.headCut_comm_opened R' (copiedPt S) (copiedPt_flips Y.M) hflip J QmS
      (Y.scaledLegs_hJ L R' J hw c hρ) (Y.scaledLegs_headQ L hw c hχ hzχ h₁ hl hz hr hV) false j iL i)
    (fun j iR i => ResolvedChargedData.headCut_comm_opened R' (copiedPt S) (copiedPt_flips Y.M) hflip J QmS
      (Y.scaledLegs_hJ L R' J hw c hρ) (Y.scaledLegs_headQ L hw c hχ hzχ h₁ hl hz hr hV) true j iR i)
    (fun j iL => by
      rw [ResolvedChargedData.pairPass_carrier (V := (openedNewCodes Dt L).V') (W := (openedNewCodes Dt L).W') X j]
      exact ResolvedChargedData.headCut_right R' (copiedPt S) (copiedPt_flips Y.M) hflip false j iL)
    (fun j iR => by
      rw [ResolvedChargedData.pairPass_carrier (V := (openedNewCodes Dt L).V') (W := (openedNewCodes Dt L).W') X j]
      exact ResolvedChargedData.headCut_right R' (copiedPt S) (copiedPt_flips Y.M) hflip true j iR)
    (fun j iL iR p q => ResolvedChargedData.headCut_mem_range_of_at R' (copiedPt S) X hfield j iL iR p q)
    (srtJ_old_nodup L)

set_option hygiene false in
local notation "EXS" => X.extendedReadersOfOpened J hmem hright

set_option hygiene false in
local notation "HCS" => Y.cellHeadCutsScaled L R' X J hmem hright hflip hfield hw c hρ hχ hzχ h₁ hl hz hr hV

set_option hygiene false in
local notation "HLS" => Y.cellHeadLegsScaled L R' X J hmem hright hflip hfield hw c hρ hχ hzχ h₁ hl hz hr hV

set_option hygiene false in
local notation "LRS" => Y.cellHeadLegReadsScaled L R' X J hmem hright hflip hfield hw c hρ hχ hzχ h₁ hl hz hr hV

open scoped SymPlGH.Notation.KZ Notation.PZ

set_option hygiene false in
local notation "HRZ" => (HCS).refinePlace (Sum.inr RNatSort.centre) ρZ hρZ hcrossZ hcommZ hrightZ hmemZ

set_option hygiene false in
local notation "HLRZ" => ResolvedChargedData.ExtendedReaders.HeadCuts.refinePlaceLegs (hρZ := hρZ)
  (hcross := hcrossZ) (hcomm := hcommZ) (hright := hrightZ) (hmem := hmemZ) (HLS)
  (fun j => ResolvedChargedData.centreLeg_nodup (L := L) j)

set_option hygiene false in
local notation "LRRZ" => ResolvedChargedData.ExtendedReaders.HeadCuts.refinePlaceReads (hρZ := hρZ)
  (hcross := hcrossZ) (hcomm := hcommZ) (hright := hrightZ) (hmem := hmemZ) (HLS)
  (fun j => ResolvedChargedData.centreLeg_nodup (L := L) j) (LRS)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
