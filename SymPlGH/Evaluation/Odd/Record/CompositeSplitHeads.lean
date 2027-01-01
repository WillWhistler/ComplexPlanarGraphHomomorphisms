module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellHeadCutsQ
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedHeadCutsField
public import SymPlGH.Evaluation.Odd.Record.FrobPairReaders
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJChartWCut
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLegRMul
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLegsChart
public import SymPlGH.Assembly.Notation
public import SymPlGH.Evaluation.Odd.Record.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.CellHeadPieceCountsAt

/-!
# The head cuts of the position split at a cell (Section 15)

See Section 15.

For `c` times the action of the comparison codes by the legs of the chart of the host letters, the head cuts of the
two old codes at their copied points (`headAction` at `copiedPt`) satisfy the laws of `HeadCuts.ofPlaces`: they
commute with each other (`splitHeads_cross`) and with the opened readers of the comparison codes (`splitHeads_commL`,
`splitHeads_commR`), they are right linear (`splitHeads_rightL`, `splitHeads_rightR`), the entries of their products
lie in the record field (`splitHeads_mem`), and the old sorts are distinct from the comparison sorts
(`splitHeads_nodup`). These are the head-cut inputs of `RNatCell.CompositeSplitInputs.ofPoints`, with `H₀`, `HL₀`,
`LR₀` the head cuts at the places, their legs and their leg readings (`rfl`).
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

/-- The middle action of a scaled action is the scaled middle action. -/
alias middleAction_smul' := SymPlGH.Evaluation.Odd.Record.middleAction_smul

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  {Dt : RNatSort → OpenedCode S} (L : CrossLaws Dt) {Cd : (openedNewCodes Dt L).family.Coords} {k : ℕ}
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
  (hw : ∀ j, (Dt (RNatSort.comp j)).word =
    Y.keptWord ((Y.jRealWord ⊗ Y.jRealWord) ⊗ (Y.jRealWord ⊗ Y.jRealWord))) (c : ℂ)
  (hρ : J.ρ = openedPointAction Dt L (fun j x => c • Y.cellLegsAct Dt Y.jHostChartW hw j x))
  (hV : ∀ t m, (Dt t).passV m = restrictProbePassage (srcMat D m) ((Dt t).passW m))

open scoped Notation.EX Notation.HA

set_option hygiene false in
local notation "QmS" => (fun j => middleAction (openedCodeOpening Dt L (RNatSort.comp j)).emb
  (fun x => c • Y.cellLegsAct Dt Y.jHostChartW hw j x))

include hρ in
/-- The slices of the scaled legs of the chart of the host letters are the passed partitions of their middle
actions. -/
theorem splitHeads_hJ (j : Fin 2) (h : ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp j))).H) :
    placeSlice (J.ρ j) h = refPassedPartition
      ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass
        (Sum.inr (RNatSort.comp j))) id
      (middleAction (openedCodeOpening Dt L (RNatSort.comp j)).emb
        (fun x => c • Y.cellLegsAct Dt Y.jHostChartW hw j x)) h := by
  rw [hρ]
  rfl

include hV in
/-- The head blocks commute with the scaled middle actions of the legs of the chart of the host letters. -/
theorem splitHeads_headQ (j : Fin 2) (o : Bool) (c' : S.outer.X o)
    (l : ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp j))).H) :
    (passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass (Sum.inl o))
        (copiedPt S o) c' ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)) *
        middleAction (openedCodeOpening Dt L (RNatSort.comp j)).emb
          (fun x => c • Y.cellLegsAct Dt Y.jHostChartW hw j x) l =
      middleAction (openedCodeOpening Dt L (RNatSort.comp j)).emb
          (fun x => c • Y.cellLegsAct Dt Y.jHostChartW hw j x) l *
        (passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass
          (Sum.inl o)) (copiedPt S o) c' ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)) := by
  rw [middleAction_smul', Matrix.mul_smul, Matrix.smul_mul,
    cellLegs_headQ (Y := Y) L hw Y.jHostChartW_actual Y.realize_jHostChartW_lact Y.jRealWord_pair_wire
      (Y.cellLegL_actual Y.jHostChartW_actual) (Y.cellLegL_cut Y.jHostChartW)
      (Y.cellLegR_actual Y.jHostChartW_actual) hV j o c' l]

include Y hflip in
/-- **The two head cuts at the copied points commute** (the input `hcross` of the position split). -/
theorem splitHeads_cross : ∀ j iL iR,
    X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl false) (HA false j) iL *
      X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl true) (HA true j) iR =
    X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl true) (HA true j) iR *
      X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl false) (HA false j) iL :=
  fun j iL iR => ResolvedChargedData.headCut_comm_headCut R' (copiedPt S) (copiedPt_flips Y.M) hflip j iL iR

include Y hflip hρ hV in
/-- **The left head cut commutes with the opened readers of the comparison codes** (the input `hcommL`). -/
theorem splitHeads_commL : ∀ j iL i,
    X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl false) (HA false j) iL *
      X.legPairReader (EX).srt (EX).rs (EX).img (EX).act j i =
    X.legPairReader (EX).srt (EX).rs (EX).img (EX).act j i *
      X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl false) (HA false j) iL :=
  fun j iL i => ResolvedChargedData.headCut_comm_opened R' (copiedPt S) (copiedPt_flips Y.M) hflip J QmS
    (Y.splitHeads_hJ L R' J hw c hρ) (Y.splitHeads_headQ L hw c hV) false j iL i

include Y hflip hρ hV in
/-- **The right head cut commutes with the opened readers of the comparison codes** (the input `hcommR`). -/
theorem splitHeads_commR : ∀ j iR i,
    X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl true) (HA true j) iR *
      X.legPairReader (EX).srt (EX).rs (EX).img (EX).act j i =
    X.legPairReader (EX).srt (EX).rs (EX).img (EX).act j i *
      X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl true) (HA true j) iR :=
  fun j iR i => ResolvedChargedData.headCut_comm_opened R' (copiedPt S) (copiedPt_flips Y.M) hflip J QmS
    (Y.splitHeads_hJ L R' J hw c hρ) (Y.splitHeads_headQ L hw c hV) true j iR i

include Y hflip in
/-- **The left head cut is right linear** (the input `hrightL`). -/
theorem splitHeads_rightL : ∀ j iL, actionReader (Y := WordIdx X.base.letterDim (X.pairOf j)) R'.toSlotFrame.mul
      (R'.copyImage (Sum.inl false) iL) (fun h => (placeSlice (HA false j) h)ᴴ) *
      rightActThrough R'.toSlotFrame.mul (X.pairPass j)ᴴ =
    rightActThrough R'.toSlotFrame.mul (X.pairPass j)ᴴ *
      (actionReader (Y := WordIdx X.base.letterDim (X.pairOf j)) R'.toSlotFrame.mul
        (R'.copyImage (Sum.inl false) iL) (fun h => (placeSlice (HA false j) h)ᴴ) ⊗ₖ
        (1 : Matrix (Fin k) (Fin k) ℂ)) := fun j iL => by
  rw [ResolvedChargedData.pairPass_carrier (V := (openedNewCodes Dt L).V') (W := (openedNewCodes Dt L).W') X j]
  exact ResolvedChargedData.headCut_right R' (copiedPt S) (copiedPt_flips Y.M) hflip false j iL

include Y hflip in
/-- **The right head cut is right linear** (the input `hrightR`). -/
theorem splitHeads_rightR : ∀ j iR, actionReader (Y := WordIdx X.base.letterDim (X.pairOf j)) R'.toSlotFrame.mul
      (R'.copyImage (Sum.inl true) iR) (fun h => (placeSlice (HA true j) h)ᴴ) *
      rightActThrough R'.toSlotFrame.mul (X.pairPass j)ᴴ =
    rightActThrough R'.toSlotFrame.mul (X.pairPass j)ᴴ *
      (actionReader (Y := WordIdx X.base.letterDim (X.pairOf j)) R'.toSlotFrame.mul
        (R'.copyImage (Sum.inl true) iR) (fun h => (placeSlice (HA true j) h)ᴴ) ⊗ₖ
        (1 : Matrix (Fin k) (Fin k) ℂ)) := fun j iR => by
  rw [ResolvedChargedData.pairPass_carrier (V := (openedNewCodes Dt L).V') (W := (openedNewCodes Dt L).W') X j]
  exact ResolvedChargedData.headCut_right R' (copiedPt S) (copiedPt_flips Y.M) hflip true j iR

include hfield in
/-- **The products of the head cuts have their entries in the record field** (the input `hmem`). -/
theorem splitHeads_mem : ∀ j iL iR p q,
    (X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl false) (HA false j) iL *
      X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl true) (HA true j) iR) p q ∈
      X.L.complexEmbedding.range :=
  fun j iL iR p q => ResolvedChargedData.headCut_mem_range_of_at R' (copiedPt S) X hfield j iL iR p q

/-- **The old sorts are distinct from the sorts of the readers of the comparison codes** (the input `hnodup`). -/
theorem splitHeads_nodup : ∀ j, (((EX).rs j).w ++ ([Sum.inl false, Sum.inl true] :
    List X.base.sorts)).Nodup := fun j => by
  exact (by simp [ResolvedChargedData.srtJ] : [(ResolvedChargedData.srtJ (L := L)) j,
    (Sum.inl false : Bool ⊕ (openedNewCodes Dt L).τ), Sum.inl true].Nodup)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
