module

public import SymPlGH.Assembly.SolutionOpenWired
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreHostAbsorbGram
public import SymPlGH.Util.KernelRwShared
public import SymPlGH.Util.KernelParts
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreCutsTurnedComm
public import SymPlGH.Evaluation.Odd.Record.FramePieceCountsOrth
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreHostAction
public import SymPlGH.Evaluation.Odd.Record.Notation
public import SymPlGH.Evaluation.Odd.Record.HeadPieceCountsPositions
public import SymPlGH.Evaluation.Odd.Record.Centre.CentrePlaceCutBlocks
public import SymPlGH.Evaluation.Odd.Record.HeadCutsCentreRefined
public import SymPlGH.Evaluation.Odd.Record.CompositeSplitHeads
public import SymPlGH.Evaluation.Odd.Record.CompositeFrameInputs
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreHostBridges
public import SymPlGH.Evaluation.Odd.Record.ExtendedReadersOpened
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedReaderCarried
public import SymPlGH.Evaluation.Odd.Record.Centre.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCopiedFlipDiag
public import SymPlGH.Evaluation.Odd.Record.PlaceCutEntriesField
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnedShore
public import SymPlGH.Assembly.CellsJCentreActNatural
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreCarriedParts
public import SymPlGH.Evaluation.Odd.Record.CompositeCountsTraces
public import SymPlGH.Evaluation.Odd.Record.HeadPieceRightMet
public import SymPlGH.Evaluation.Odd.Record.CarriedHeadsLetterTwo
public import SymPlGH.Evaluation.Odd.Record.Cell.CellQPJWhole
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Complex.Basic
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnedNatural
public import SymPlGH.Evaluation.Odd.Codes.CopyRowAction
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostDBPos
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreSupportMasks
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import SymPlGH.Evaluation.Odd.Record.FrobPairReaders
public import SymPlGH.Evaluation.Odd.Record.Cell.CellHeadPieceCoarseLeft
public import SymPlGH.Evaluation.Odd.Codes.FrobOpenedPlaces
public import SymPlGH.Evaluation.Odd.Codes.TraceColumnGram
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCarriedMask
public import SymPlGH.Evaluation.Odd.Record.HeadProjectionsOuter
public import SymPlGH.Evaluation.Odd.Codes.PlaceGramSupport
public import SymPlGH.Evaluation.Odd.Codes.PlaceLiveSupport
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedSuppCentral
public import SymPlGH.Evaluation.Odd.Record.FrobPairMate
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Assembly.Notation

/-!
# The frame counts of the head pieces at every cell from the host action of the centre
(Lemma 15.17)

See Lemmas 15.17 and 13.19.

At every cell, with the comparison codes on the sub-codes of the whole bundle and the scaled legs of the chart of the
host letters as their action, the copied points cross the codes literally (`sortsLeftD_copiedFlip`) and the passages
through `V` are restricted from those through `W` (by definition), so the composite head cuts with the host action of
the centre for an action `A` of the coordinates of the opened word of the centre on the head letter have the counts
of the block dimension of the cell with the heads of the frame (`RNatCell.composite_countsAt_heads_centreHost`): the
frame premise of `statements_of_open` (`cellsJFrameCounts_of_centre`), from the laws of `A` (naturality, action by
places, commutation with the middle actions of the legs, actuality, algebraic slices), the absorption of the
readers by its cuts at each block and the coarse and right traces at the blocks met.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false

namespace SymPlGH.Assembly.OuterJoin

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Evaluation.Parity
open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
  SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix SymPlGH.Evaluation.Odd.Record
open SymPlGH.Even.Record (pointReaders PassReaderNatural)
open ResolvedChargedData ResolvedChargedData.ExtendedReaders
open scoped Kronecker
open SymPlGH.Evaluation.Odd (OddSupportPair)

set_option quotPrecheck false
open scoped Notation.SCc Notation.DtD Notation.HWc Notation.cSc SymPlGH.Notation.Lp Notation.EX SymPlGH.Notation.HA
  SymPlGH.Notation.ZA SymPlGH.Notation.PWc

set_option hygiene false in
local notation "PcC" => Pc C hs finite roots pair S cell L

set_option hygiene false in
local notation "fZC" => fZ C hs finite roots pair S cell L

set_option hygiene false in
local notation "ZcC" => Zc C hs finite roots pair S cell L

open scoped SymPlGH.Notation.KJ Notation.WLC_DhN_etc Notation.ActC Notation.QJ_2 SymPlGH.Notation.HLn_HRn Notation.HZn
  Notation.HJn Notation.PassFN SymPlGH.Notation.PassN

/-- The constant of the dimension counts of the head pieces at a cell is positive. -/
theorem _root_.SymPlGH.Evaluation.Odd.Record.RNatCell.countScale_pos {q : ℕ} {P : Presentation q q}
    {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ} [NeZero period]
    {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)} {S : ChargedSupportInputs D period pair}
    {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType} [Nonempty pair.rightSupport]
    [Nonempty pair.leftSupport] (cell : RNatCell S C finite) : 0 < cell.countScale :=
  RNatCell.hostDB_pos cell

/-- **The action of the coordinates of the opened word of the centre on the head letters at every
cell** (Lemma 15.17): the turned action of the centre `centreTurnAct κ e` on `l(L, −1)` and its conjugate
by the unitary of the grade of `l(R, 1)` on `l(R, 1)` (`centreHeadAct`), with `e` the projection of the code of the
centre and `κ = a / s` (`centreKappa`). -/
def cellsJCentreAct :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD), Fin 2 → openedIdx S (DtD RNatSort.centre).word → Matrix (Fin q) (Fin q) ℂ :=
  fun C hs finite roots pair _ _ S cell L =>
    RNatCell.centreHeadAct (Y := cell) (Dt := DtD) rfl (RNatCell.centreKappa cell) (RNatCell.zWordCode cell).eOf

/-- The pair passage of a charged datum over a frame resolution is an isometry: it is the passage through the pair
carrier (`ResolvedChargedData.pairPass_carrier`). -/
theorem cellsJ_pairPass_unitary {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp}
    {period : ℕ} [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
    {S : ChargedSupportInputs D period pair} {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt}
    {Cd : (openedNewCodes Dt L).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
    (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
      (openedNewCodes Dt L).letterSort
      (pointReaders R'.toSlotFrame ((openedNewCodes Dt L).points R') ((openedNewCodes Dt L).readers R')))
    (a : Fin 2) : (X.pairPass a)ᴴ * X.pairPass a = 1 := by
  rw [ResolvedChargedData.pairPass_carrier (V := (openedNewCodes Dt L).V') (W := (openedNewCodes Dt L).W') X a]
  exact (R'.carrierPass_unitary _).1

/-- **The action of the centre at every cell is natural for the passages of every code through the head letters**
(Section 15; the premise `hActZ` of `cellsJFrameCounts_of_centre`): from the realized
sub-codes and their bridges (`cellsJCentreAct_natural_of_turn`). -/
theorem cellsJCentreAct_natural :
    type_of% (@cellsJCentreAct_natural_of_turn @cellsJCentreAct
      (fun {_ _ _ _ _} C hs finite roots pair _ _ S cell L => RNatCell.centreKappa cell)
      (fun {_ _ _ _ _} C hs finite roots pair _ _ S cell L => by kernel_refl)) :=
  cellsJCentreAct_natural_of_turn @cellsJCentreAct
    (fun {_ _ _ _ _} C hs finite roots pair _ _ S cell L => RNatCell.centreKappa cell)
    (fun {_ _ _ _ _} C hs finite roots pair _ _ S cell L => by kernel_refl)

end SymPlGH.Assembly.OuterJoin
