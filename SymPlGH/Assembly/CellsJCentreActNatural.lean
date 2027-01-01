module

public import SymPlGH.Assembly.SolutionOpenWired
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnedWholeD
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreCupOwn
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Util.KernelTactics
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Assembly.Notation

/-!
# The action square of the turned action of the centre at every cell (Section 15)

Section 15.

At every cell, with the comparison codes on the sub-codes of the whole bundle (`cellsJWholeDiag`: the sub-codes onto
the whole ranges, whose isometries in the coordinates of the ranges are the identity), the realizations of the codes
of the cell at the sorts are bridged: the grade code and the code of the centre by their sort bridges, the comparison
codes on the cut range by theirs (`jCutCompEveryBridge`). So any action of the coordinates of the opened word of the
centre on the head letters that is the turned action of the centre by its projection `(zWordCode cell).eOf`, at any
scale, is natural for the passage of every code through the head letters: the premise `hActZ` of
`cellsJFrameCounts_of_centre` (`cellsJCentreAct_natural_of_turn`).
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
open SymPlGH.Even.Record (PassReaderNatural)
open scoped Kronecker
open SymPlGH.Evaluation.Odd (OddSupportPair)

set_option quotPrecheck false
open scoped Notation.SCc Notation.DtD

/-- **The action square `hActZ` of the turned action of the centre at every cell** (Section 15):
for an action `A` at every cell of the coordinates of the opened word of the centre on the head letters
that is the turned action of the centre by its projection at a scale `κ`, `A` is natural for the passage of every code
through the head letters, the line the cable of the opened word of the centre (the premise `hActZ` of
`cellsJFrameCounts_of_centre`). -/
theorem cellsJCentreAct_natural_of_turn
    (A : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD), Fin 2 → openedIdx S (DtD RNatSort.centre).word → Matrix (Fin q) (Fin q) ℂ)
    (κ : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD), ℂ)
    (hA : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD),
          A C hs finite roots pair S cell L = RNatCell.centreHeadAct (Y := cell) (Dt := DtD) rfl
            (κ C hs finite roots pair S cell L) (RNatCell.zWordCode cell).eOf) :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) j t, PassReaderNatural
            ((pairFirstCarrier (2 ^ s) (openedNewCodes DtD L).V' (openedNewCodes DtD L).W' j).pass t)
            ((openedCodeOpening DtD L RNatSort.centre).cable t) (A C hs finite roots pair S cell L j) := by
  intro q P Rp D s C hs finite roots pair i₁ i₂ S cell L j t
  have hB := RNatCell.sortsRealized_bridge_cell cell (two_lt_two_pow hs) cell.gradeLetterDataOld
    cell.centreLetterDataOld (jCutCompEvery jCutDataEvery C hs finite roots pair S cell)
    (RNatCell.realizedBridge_of_sortBridge cell (cell.gradeSortBridge cell.gradeLetterDataOld) (two_lt_two_pow hs))
    (RNatCell.realizedBridge_of_sortBridge cell (cell.centreSortBridge cell.centreLetterDataOld) (two_lt_two_pow hs))
    (fun i => RNatCell.realizedBridge_of_sortBridge cell
      (jCutCompEveryBridge jCutDataEvery C hs finite roots pair S cell i) (two_lt_two_pow hs))
  have h := RNatCell.centreHeadAct_hActZ_sortsD (two_lt_two_pow hs) SCc
    (cellsJWholeDiag C hs finite roots pair S cell).1 (cellsJWholeDiag C hs finite roots pair S cell).2.1
    (fun i => by
      exact RNatCell.CellDiagData.ofWhole_v_mul (jCutCompEvery jCutDataEvery C hs finite roots pair S cell i))
    hB L rfl (κ C hs finite roots pair S cell L) (RNatCell.zWordCode cell).he (RNatCell.zWordCode cell).e_idem j t
  rw_last crossApp% (@hA) q P Rp D s C hs finite roots pair i₁ i₂ S cell L
  kernel_exact h

end SymPlGH.Assembly.OuterJoin
