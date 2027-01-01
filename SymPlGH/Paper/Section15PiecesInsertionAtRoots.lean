module

public import SymPlGH.Paper.Section15PiecesInsertionAtCell
public import SymPlGH.Paper.Section15Lemma1517PrintedFull
public import SymPlGH.Paper.Section15RootsPresentation

/-!
# Insertion at every cell over a presentation with conjugation and roots
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Classical
open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

open SymPlGH.Paper.Section15 SymPlGH.Evaluation.Odd.Record.RNatCell


open SymPlGH.Assembly.OuterJoin

set_option maxHeartbeats 2000000 in
/-- Lemma 15.76 at every place, numbering and opening of every cell over a presentation
with conjugation and roots. The premise on the codes is discharged by the cell laws. -/
theorem lemma_15_76_at_roots :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
      (_ : D.ConjugationRoots)
      (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
      [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
      {pc : CodeFamily.Tup (shoreFamily cell.M) bundleSort → ℂ} (hpc : IsPlace cell.M bundleSort pc)
      {Cs : (jointFamily cell.lxfer (partCFamily cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive
        cell.d.conjMirror hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k) (O : OuterOpening (shoreFamily cell.M)),
      InsertionAtCell cell (two_lt_two_pow hs) hpc Rs O := by
  intro q P Rp D s C hs finite roots pair _ _ S cell pc hpc Cs k Rs O
  obtain ⟨a₀⟩ := Lemma1517Stubs.RNatCell.centreSummand_nonempty cell
  exact lemma_15_76_printed_cells cell (two_lt_two_pow hs) cell.gradeLetterDataOld cell.centreLetterDataOld
    (jCutCompEvery jCutDataEvery C hs finite roots pair S cell) (cellsJWholeDiag C hs finite roots pair S cell).1
    (cellsJWholeDiag C hs finite roots pair S cell).2.1 (cellsJ_crossLaws C hs finite roots pair S cell) a₀ hpc Rs O

end SymPlGH.Paper.Section15Steps

