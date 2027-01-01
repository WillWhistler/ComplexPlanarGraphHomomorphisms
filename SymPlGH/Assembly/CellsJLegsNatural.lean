module

public import SymPlGH.Assembly.SolutionOpenWired
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnedWholeD
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreCupOwn
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsNaturalSortsD
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Assembly.Notation

/-!
# The slices of the action of the comparison codes by the scaled legs are natural at every cell
(Section 15)

Section 15 (the action is natural for the code passages by the action squares and the
braid relation), Section 13 (opened points).

At every cell, with the comparison codes on the sub-codes of the whole bundle (`cellsJWholeDiag`), the realizations of
the codes of the cell at the sorts are bridged (the grade code and the code of the centre by their sort bridges, the
comparison codes by `jCutCompEveryBridge`), and the half-passages of the codes are read along the source. The chart
of the host letters is actual and carries its slot conjugates, so the action squares of its legs hold for every code,
and the slices of the action of the comparison codes by its scaled legs (the passed partitions of the middle actions)
are natural for the passage of every code through the pair and through the comparison code: the premise `hnatJ` of
`cellsJFrameCounts_of_centre` (`cellsJLegs_natural`, by `RNatCell.scaledLegs_natural_sortsD`).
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
open scoped Notation.SCc Notation.DtD Notation.HWc Notation.cSc Notation.ActC SymPlGH.Notation.PassN

/-- **The slices of the action of the comparison codes by the scaled legs of the chart of the host letters are natural
at every cell** (Section 15; the premise `hnatJ` of `cellsJFrameCounts_of_centre`): for
the passage of every code through the pair of each fused letter and through its comparison code, from the action
squares of the legs of the actual chart of the host letters carrying its slot conjugates, with the realized codes of
the cell bridged and the sub-codes onto the whole ranges keeping their realizations. -/
theorem cellsJLegs_natural :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) j t,
      PassReaderNatural (PassN j t) ((openedNewCodes DtD L).family.T t (Sum.inr (RNatSort.comp j)))
        (placeSlice (openedPointAction DtD L ActC j)) := by
  intro q P Rp D s C hs finite roots pair inR inL S cell L j t
  have hB := RNatCell.sortsRealized_bridge_cell cell (two_lt_two_pow hs) cell.gradeLetterDataOld
    cell.centreLetterDataOld (jCutCompEvery jCutDataEvery C hs finite roots pair S cell)
    (RNatCell.realizedBridge_of_sortBridge cell (cell.gradeSortBridge cell.gradeLetterDataOld) (two_lt_two_pow hs))
    (RNatCell.realizedBridge_of_sortBridge cell (cell.centreSortBridge cell.centreLetterDataOld) (two_lt_two_pow hs))
    (fun i => RNatCell.realizedBridge_of_sortBridge cell
      (jCutCompEveryBridge jCutDataEvery C hs finite roots pair S cell i) (two_lt_two_pow hs))
  have h := crossApp% (@RNatCell.scaledLegs_natural_sortsD) q P Rp D (2 ^ s) (inferInstance : NeZero (2 ^ s)) pair S
    C finite inR inL cell (two_lt_two_pow hs) SCc (cellsJWholeDiag C hs finite roots pair S cell).1
    (cellsJWholeDiag C hs finite roots pair S cell).2.1
    (fun i => RNatCell.CellDiagData.ofWhole_v_mul (jCutCompEvery jCutDataEvery C hs finite roots pair S cell i))
    hB L (cell.jRealWord ⊗ cell.jRealWord) cell.jHostChartW HWc
    ((cellsJWholeDiag C hs finite roots pair S cell).2.2.2.1 * cSc) cell.jHostChartW_actual
    (RNatCell.conjNatE_jHostChartW cell) j t
  kernel_exact h

end SymPlGH.Assembly.OuterJoin
