module

public import SymPlGH.Evaluation.Odd.Record.HeadCutsCentreRefined
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreHostAction
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnedNatural
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# Head cuts refined by the turned action of the centre at a cell (Lemma 15.17)

See Lemma 15.17.

`RNatCell.CentreCutsTurned`: at a cell whose code of the centre has the opened word of the host, **the head cuts are
refined at the copied points by the host action of the turned action of the centre** `centreHeadAct κ e` at the scale
`κ = centreKappa` and the projection `e` of the code of the centre (`HeadCuts.CentreRefinedCuts` at
`centreHostAction`). The head cuts of the frame counts at the cells are of this form; the landing of a block on a
refined piece reads the place cut of the centre through the column of the turned action.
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

/-- **The head cuts are refined by the turned action of the centre** (Lemma 15.17):
whenever the code of the centre has the opened word of the host, the head cuts are refined at the copied points by the
host action of `centreHeadAct κ e` (`κ = centreKappa`, `e` the projection of the code of the centre). -/
def CentreCutsTurned {Dt : RNatSort → OpenedCode S} (L : CrossLaws Dt) {Cd : (openedNewCodes Dt L).family.Coords}
    {k : ℕ} {R' : Cd.FrameResolution k}
    {X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
      (openedNewCodes Dt L).letterSort
      (pointReaders R'.toSlotFrame ((openedNewCodes Dt L).points R') ((openedNewCodes Dt L).readers R'))}
    {E : X.ExtendedReaders} (H : E.HeadCuts) : Prop :=
  ∀ hw : (Dt RNatSort.centre).word = keptWord Y (HostY).obj,
    H.CentreRefinedCuts (fun j => centreHostAction Dt L
      (centreHeadAct (Y := Y) (Dt := Dt) hw ((zWordCode Y).a / (hadamardClassScale
        (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) * chartUnitScale (Fin q) pair.leftSupport))
        (zWordCode Y).eOf) j)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
