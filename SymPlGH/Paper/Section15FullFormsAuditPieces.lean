module

public import SymPlGH.Paper.Section15Lemma1517Assembly
public import SymPlGH.Paper.Section15FurtherCutCell
public import SymPlGH.Paper.Section15Lemma1571BlocksUnique

/-!
# Lemma 15.17 in full

**Lemma 15.17 (pieces)** with its first sentence and the cut at either letter of (b) (`lemma_15_17_full_all`): at
every cell and place, the four parts (a)–(d) (`Lemma1517AtCell`); in (b), the cut of a piece by a numbered label of
the centre, at its first letter and at its second, is a realisable projection below the piece, equal to the piece
multiplied on either side by one central element of `𝒩`, and a further cut by a summand agrees with the piece on
every simple summand of `𝒩` that it meets (`furtherCut_at_cell`); and each piece lies between exactly one ordered pair
of summands of the grade-zero algebra at every cut of Lemma 15.71 on which it is nonzero.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Paper.Section15 SymPlGH.Evaluation.Odd.Record.RNatCell SymPlGH.Assembly.OuterJoin
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

set_option maxHeartbeats 4000000 in
/-- **Lemma 15.17 (pieces)** in full, at every cell of every support pair of a two-power cyclic presentation of period
`2 ^ s`, `1 < s`, of finite type with conjugation roots, and at every place. -/
theorem lemma_15_17_full_all :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
      (roots : D.ConjugationRoots)
      (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
      [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
      {pc : CodeFamily.Tup (shoreFamily cell.M) bundleSort → ℂ} (hpc : IsPlace cell.M bundleSort pc),
      Section15.RNatCell.Lemma1517AtCell cell (two_lt_two_pow hs) hpc ∧
      (∀ {Cs : (jointFamily cell.lxfer (partCFamily cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive
          cell.d.conjMirror hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k) (x : Cs.X pieceSort)
          (i : Cs.X centreSortJ),
        type_of% (furtherCut_at_cell C hs finite roots pair S cell hpc Rs x i)) ∧
      (∀ {Cs : (jointFamily cell.lxfer (partCFamily cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive
          cell.d.conjMirror hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k) (O : OuterOpening (shoreFamily cell.M)),
        type_of% (lemma_15_71_printed_full_blocks_and_unique C hs finite roots pair S cell hpc Rs O).2) := by
  intro q P Rp D s C hs finite roots pair _ _ S cell pc hpc
  exact ⟨lemma_15_17_printed_core C hs finite roots pair S cell hpc,
    fun Rs x i => furtherCut_at_cell C hs finite roots pair S cell hpc Rs x i,
    fun Rs O => (lemma_15_71_printed_full_blocks_and_unique C hs finite roots pair S cell hpc Rs O).2⟩

/-- **Lemma 15.17 (pieces).** The printed statement: `lemma_15_17_full_all`. -/
alias lemma_15_17_printed := lemma_15_17_full_all

end SymPlGH.Paper.Section15Steps
