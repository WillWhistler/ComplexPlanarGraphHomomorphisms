module

public import SymPlGH.Paper.Section15Lemma1576PrintedCells
public import SymPlGH.Paper.Section15Lemma1517PrintedFull
public import SymPlGH.Paper.Section15RootsPresentation

/-!
# Lemma 15.76 ((T3) insertion) as printed

* `lemma_15_76_printed_full`: **Lemma 15.76 as printed** (`InsertionAtCellPrinted`) at every place, numbering and
  opening of every cell over a two-power cyclic presentation of finite type with conjugation and roots.

Paper: Lemma 15.76.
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
/-- **Lemma 15.76 ((T3) insertion) as printed** at every place, numbering and opening of every cell over a two-power
cyclic presentation of finite type with conjugation and roots: `arc^* arc = ϰ k_{T₁}` with `ϰ > 0`, the matrix of
`E_arc` at the cut reached after `T₁` in the carried coordinates is `φφ^*` for a unit vector `φ` of definite parity,
the insertion of a realisable projection on the string `T₁ T₂` is `ϰ` times a realisable projection, the passage of the
arcs, and the matrix of the insertion (`InsertionAtCellPrinted`). -/
theorem lemma_15_76_printed_full :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
      (_ : D.ConjugationRoots)
      (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
      [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
      {pc : CodeFamily.Tup (shoreFamily cell.M) bundleSort → ℂ} (hpc : IsPlace cell.M bundleSort pc)
      {Cs : (jointFamily cell.lxfer (partCFamily cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive
        cell.d.conjMirror hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k) (O : OuterOpening (shoreFamily cell.M)),
      InsertionAtCellPrinted cell (two_lt_two_pow hs) hpc Rs O := by
  intro q P Rp D s C hs finite roots pair _ _ S cell pc hpc Cs k Rs O
  obtain ⟨a₀⟩ := Lemma1517Stubs.RNatCell.centreSummand_nonempty cell
  exact insertionAtCellPrinted_of_data cell (two_lt_two_pow hs) cell.gradeLetterDataOld cell.centreLetterDataOld
    (jCutCompEvery jCutDataEvery C hs finite roots pair S cell) (cellsJWholeDiag C hs finite roots pair S cell).1
    (cellsJWholeDiag C hs finite roots pair S cell).2.1 (cellsJ_crossLaws C hs finite roots pair S cell) a₀ hpc Rs O

/-- **Lemma 15.76 ((T3) Insertion).** The printed statement: `lemma_15_76_printed_full`. -/
alias lemma_15_76_printedCut := lemma_15_76_printed_full

end SymPlGH.Paper.Section15Steps
