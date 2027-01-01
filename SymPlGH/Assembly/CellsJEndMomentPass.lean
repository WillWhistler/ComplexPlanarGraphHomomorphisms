module

public import SymPlGH.Assembly.CellsJEndMomentData
public import SymPlGH.Util.KernelParts
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairFirstMarginal
public import SymPlGH.Evaluation.Odd.Record.Cell.CellJZCutPushNatural
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Assembly.Notation

/-!
# The Gram of the whole marginal commutes with the first passage at every cell (Lemma 15.17)

Lemma 15.17 (the half-passages through `V` and `Vᵛ`, with the source identification),
Lemma 15.17 (the sub-code on an isometry into the range), Lemma 15.17 (the first position map,
natural for the carriers).

At every cell and pair `j`, the whole marginal `f = c Mᴴ` (`M` the push-forward of the comparison code to the centre on
the cut range, read on the sub-code of the whole bundle, `c` any scalar) is natural for the half-passages through the
left carrier of the last kept grade, with its adjoint natural back (`marginal_passNatural`,
`marginal_adj_passNatural`), so `U = f fᴴ` commutes with the blocks of the compressed half-passage
(`gram_codeBlock_whole`), and a matrix commuting with those blocks commutes with the blocks of the passage through the
first letter of either pair: at `j = 0` it is the same passage, at `j = 1` it is the half-passage through the right
carrier, the one through the left carrier read along the unitary of the grade (`sortsLeftD_pairFirst_gram`). At
`c = λ_j` this is the premise `hS` of `cellsJEndMomentData_of` (`cellsJEnd_hS`).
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
open scoped Kronecker
open SymPlGH.Evaluation.Odd (OddSupportPair)

set_option quotPrecheck false
open scoped Notation.SCc Notation.DtD SymPlGH.Notation.KJ Notation.JDc

set_option maxHeartbeats 1600000 in
/-- **The Gram of the whole marginal commutes with the blocks of the passage through the first letter of the pair at
every cell** (Lemma 15.17): `Σ_l U_lh B_il = Σ_l U_il B_lh` with `U = f fᴴ` for the
whole marginal `f = λ_j Mᴴ` and `B` the blocks of the passage of the comparison code through the first letter of the
pair `j` (the premise `hS` of `cellsJEndMomentData_of`). -/
theorem cellsJEnd_hS : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
          ∀ (L : CrossLaws DtD) (j : Fin 2),
      CellsJFirstPassSq DtD L j (cellsJEndF C hs finite roots pair S cell L j) := by
  intro q P Rp D s C hs finite roots pair ι₁ ι₂ S cell L j
  have hf : MatrixPassNatural (RNatCell.passWc cell (RNatCell.zWordCode cell) (RNatCell.centreLetterPasses cell)
      (Charged.KeptGrade.last (2 ^ s)))
      (((openedNewCodes DtD L).passW (Charged.KeptGrade.last (2 ^ s))).pass (RNatSort.comp j))
      (cellsJEndF C hs finite roots pair S cell L j) := by
    kernel_exact RNatCell.marginal_passNatural cell (JDc).Dm (JDc).n (JDc).h (JDc).hs (JDc).hE
      (k := (cellsJWholeDiag C hs finite roots pair S cell).1 j)
      (kcast% ((cellsJWholeDiag C hs finite roots pair S cell).2.1 j))
      (cellsJCentreMarginalScale C hs finite roots pair S cell L j) (Charged.KeptGrade.last (2 ^ s))
  have hfa : MatrixPassNatural (((openedNewCodes DtD L).passW (Charged.KeptGrade.last (2 ^ s))).pass
      (RNatSort.comp j))
      (RNatCell.passWc cell (RNatCell.zWordCode cell) (RNatCell.centreLetterPasses cell)
        (Charged.KeptGrade.last (2 ^ s)))
      (cellsJEndF C hs finite roots pair S cell L j)ᴴ := by
    kernel_exact RNatCell.marginal_adj_passNatural cell (JDc).Dm (JDc).n (JDc).h (JDc).hs (JDc).hE
      (k := (cellsJWholeDiag C hs finite roots pair S cell).1 j)
      (kcast% ((cellsJWholeDiag C hs finite roots pair S cell).2.1 j))
      (cellsJCentreMarginalScale C hs finite roots pair S cell L j) (Charged.KeptGrade.last (2 ^ s))
  kernel_exact fun i h => RNatCell.sortsLeftD_pairFirst_gram cell (two_lt_two_pow hs) SCc
    (cellsJWholeDiag C hs finite roots pair S cell).1 (cellsJWholeDiag C hs finite roots pair S cell).2.1 L j
    _ (cellsJEndF C hs finite roots pair S cell L j) hf hfa i h

end SymPlGH.Assembly.OuterJoin
