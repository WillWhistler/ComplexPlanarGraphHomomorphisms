module

public import SymPlGH.Evaluation.Odd.Record.Centre.CentreCutsTurned
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The place cuts of the turned action of the centre commute with the old pieces (Lemma 15.17)

See Section 15.

`RNatCell.CentreCutsTurnedComm`: at a cell whose code of the centre has the opened word of the host, **the place cuts
of the host action of the turned action of the centre** `centreHeadAct κ e` (the action refining the head cuts in
`RNatCell.CentreCutsTurned`) **commute with the old pieces** `D^L_(i_L) D^R_(i_R) Θ_i` of the copied points and the
readers of the fused letters (Lemma 15.17, the joint selector of the centre on the old three-place reader).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record SymPlGH.Decision.Spaces
open ResolvedChargedData ResolvedChargedData.ExtendedReaders
open SymPlGH.Evaluation.Odd.Fine SymPlGH.CopyPartition

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.HostY

/-- **The place cuts of the turned action of the centre commute with the old pieces** (Lemma 15.17):
whenever the code of the centre has the opened word of the host, the place cuts of the host action of
`centreHeadAct κ e` (`κ = centreKappa`, `e` the projection of the code of the centre) commute with the products
`D^L_(i_L) D^R_(i_R) Θ_i` of the place cuts of the old codes at their copied points and the readers of the fused
letters. -/
def CentreCutsTurnedComm {Dt : RNatSort → OpenedCode S} (L : CrossLaws Dt) {Cd : (openedNewCodes Dt L).family.Coords}
    {k : ℕ} {R' : Cd.FrameResolution k}
    {X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
      (openedNewCodes Dt L).letterSort
      (pointReaders R'.toSlotFrame ((openedNewCodes Dt L).points R') ((openedNewCodes Dt L).readers R'))}
    {E : X.ExtendedReaders} (_H : E.HeadCuts) : Prop :=
  ∀ hw : (Dt RNatSort.centre).word = keptWord Y (HostY).obj, ∀ (j : Fin 2) x iL iR i,
    X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inr RNatSort.centre)
        (centreHostAction Dt L (centreHeadAct (Y := Y) (Dt := Dt) hw ((zWordCode Y).a / (hadamardClassScale
          (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) * chartUnitScale (Fin q) pair.leftSupport))
          (zWordCode Y).eOf) j) x *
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
      X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inr RNatSort.centre)
        (centreHostAction Dt L (centreHeadAct (Y := Y) (Dt := Dt) hw ((zWordCode Y).a / (hadamardClassScale
          (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) * chartUnitScale (Fin q) pair.leftSupport))
          (zWordCode Y).eOf) j) x

end RNatCell

end SymPlGH.Evaluation.Odd.Record
