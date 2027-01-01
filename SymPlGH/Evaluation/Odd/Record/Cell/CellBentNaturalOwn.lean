module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentNatural
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreBridge
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostLetterPassesWhole

/-!
# The naturality of the uncut host at the cell's own codes (Lemmas 15.16 and 15.17)

Lemmas 15.16 and 15.17.

At the codes of the cell at the sorts given at their left letters (`sortsLeft`), the codes are realized on the words of
their realization lists as the realizations of the codes (`sortsRealized`). So the bridges of the realizations of the
codes (`realizedBridge_of_sortBridge` from `CellSortBridge`, at the codes of the cell `cellSorts_realizedBridge`) are
the bridges of the realized codes (`sortsRealized_bridge`), and the projection, the product, the unit and the passages
through the letters of the uncut host (`wholeHostCode`, `hostLetterPassesWhole`) are natural for the passages of the
extra words (`cellNatural_ownE`, `cellNatural_ownMul`, `cellNatural_ownUnit`, `cellNatural_ownPass`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

namespace RNatCell

open SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

/-- **The bridge of the realization of a bridged code** (`CellSortBridge.cutCab_square`). -/
theorem realizedBridge_of_sortBridge {c : CellSortCode Y} (B : Y.CellSortBridge c) (hper : 2 < period) :
    RealizedBridge Y (Y.sortRealized c hper) :=
  fun T T' ψ hψ => B.cutCab_square hper T.tree T'.tree ψ hψ

/-- **The bridges of the realizations of the codes of the cell at the sorts**: the grade code and the code of the
centre by their bridges (`gradeSortBridge`, `centreSortBridge`), the comparison codes by given bridges. -/
theorem cellSorts_realizedBridge (Hg : CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses)
    (Hz : CellLetterData Y (zWordCode Y) (centreLetterPasses Y)) {comp : Fin 2 → CellSortCode Y}
    (Bc : ∀ j, Y.CellSortBridge (comp j)) (hper : 2 < period) (t : RNatSort) :
    RealizedBridge Y (Y.sortRealized (Y.cellSorts Hg Hz comp t) hper) :=
  realizedBridge_of_sortBridge Y (Y.cellSortBridges Hg Hz comp (Y.centreSortBridge Hz) Bc t) hper

variable (hper : 2 < period) (sc : RNatSort → CellSortCode Y)

variable (L : CrossLaws (cellCodes Y (Y.sortsLeft hper sc)))
  {Cd : (openedNewCodes (cellCodes Y (Y.sortsLeft hper sc)) L).family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame ((openedNewCodes (cellCodes Y (Y.sortsLeft hper sc)) L).letterSort c)}
  {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame
    (R'.carrierLetters (openedNewCodes (cellCodes Y (Y.sortsLeft hper sc)) L).charged)
    (openedNewCodes (cellCodes Y (Y.sortsLeft hper sc)) L).letterSort (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders) (hbr : ∀ t, RealizedBridge Y (Y.sortRealized (sc t) hper))

include hbr

end RNatCell

end SymPlGH.Evaluation.Odd.Record
