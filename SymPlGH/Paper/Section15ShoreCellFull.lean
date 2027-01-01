module

public import SymPlGH.Paper.Section15ShoreCell
public import SymPlGH.Paper.Section15PiecesAllPresentations

/-!
# Lemmas 15.17, 15.28 and 15.72 at one cell with the printed self-passages

At every support pair one cell whose fine family has the self-passages of the shores carries Lemma 15.28, and at
every place Lemma 15.17 and Lemma 15.72 (`exists_shoreCell_full`).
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
/-- **One cell for Lemmas 15.17, 15.28 and 15.72**: at every support pair a cell whose fine family has the
self-passages of the shores satisfies Lemma 15.28, and at every place Lemma 15.17 and Lemma 15.72. -/
theorem exists_shoreCell_full {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P}
    {D : FramedProductData P Rp} {s : ℕ} (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s)
    (finite : C.HasFiniteRawType) (roots : D.ConjugationRoots)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s)))
    [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) :
    ∃ (cell : RNatCell S C finite) (h : ShoreSelfPassages cell.M cell.d),
      type_of% ((lemma_15_28_full cell.M).2 cell.d h) ∧
      ∀ {pc : CodeFamily.Tup (shoreFamily cell.M) bundleSort → ℂ} (hpc : IsPlace cell.M bundleSort pc),
      Section15.RNatCell.Lemma1517AtCellFull cell (two_lt_two_pow hs) hpc ∧
      ∀ {Cs : (jointFamily cell.lxfer (partCFamily cell.M cell.xfer cell.roots cell.conj cell.keep
        cell.positive cell.d.conjMirror hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k)
        (O : OuterOpening (shoreFamily cell.M)),
        Lemma1572Full cell (two_lt_two_pow hs) hpc Rs O := by
  obtain ⟨cell, h⟩ := exists_shoreCell S C finite roots
  refine ⟨cell, h, (lemma_15_28_full cell.M).2 cell.d h, ?_⟩
  intro pc hpc
  refine ⟨lemma_15_17_printed_full C hs finite roots pair S cell hpc, ?_⟩
  intro Cs k Rs O
  exact lemma_15_72_printed_full C hs finite roots pair S cell hpc Rs O

end SymPlGH.Paper.Section15Steps

