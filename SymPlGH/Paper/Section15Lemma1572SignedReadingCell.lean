module

public import SymPlGH.Paper.Section15PiecesChartSignedAssembly
public import SymPlGH.Paper.Section15PiecesChartDomain1572
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostDBPos
public import SymPlGH.Paper.Section15PiecesChartSignedPairBuild
public import SymPlGH.Evaluation.Odd.Record.Cell.CellStrandBlockCountFine
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPadUnitNonempty

/-!
# Lemma 15.72(ii) at the cells: the signed reading of the algebra of a cut piece

At a cell of the odd route, at the family of Lemma 15.67(a) with one numbering adjoined, over `ℂ`, for a cut
`e ≤ sp′` as in Lemma 15.71 and the numbered summands `i`, `j` on which the chart does not vanish:

* `cutPieceSignedReading_cell_of_inputs`: in every signed coordinates `K` at `e`, the algebra of the cut piece is
  `End(ℂ^{p|q})`, `p + q = d` the residual dimension, from the inputs `CutSignedPairInputs` at `K` (the fibre algebra
  of `𝔄` at `e`, its two numbered summands of the dimension `d`, the identification of `𝖠₀` with `𝔄 ⊗ 𝔄`, and the
  readings of the product, the unit and the closure on the graded product of the two summand fibres);
* `cutPieceSignedReading_cell_of_rest`: the same from the printed fibre algebra, summands and identification at `e`
  (`cutSignedPairCore`, the residual dimension that of the vacuum of the fine cut of the cell), for two summands
  at one place, the closure `d L_(sp′)` of the piece and the closed Gram of the cut chart.

Paper: Lemma 15.72(ii); Lemma 15.71 (Step 8).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Paper.Section15 SymPlGH.Evaluation.Odd.Record.RNatCell
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q₀ : ℕ} {P : Presentation q₀ q₀} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S₀ : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Yc : RNatCell S₀ C finite)
  (hper : 2 < period)
  {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ} (hpc : IsPlace Yc.M bundleSort pc)
  {Cs : (jointFamily Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
    hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k) (O : OuterOpening (shoreFamily Yc.M))

/-- **The signed reading of the algebra of a cut piece at a cell** (Lemma 15.72(ii)): at a cut `e ≤ sp′` as in
Lemma 15.71 and numbered summands `i`, `j` on which the chart does not vanish, in every signed coordinates `K` at `e`
with the inputs `CutSignedPairInputs` at `K`, the algebra of the cut piece is read as that of a graded matrix algebra
`ℂ^(p|q)`, `p + q = d`. -/
theorem cutPieceSignedReading_cell_of_inputs (x : Cs.X pieceSort) {e : Fin k → ℂ} (hc : IsNumCentralProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e)
    (hC : InNumberedC Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
      (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) Rs O e)
    (hdiag : ClosedDiagramsScalarOn Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e)
    (hle : regAlgProd (frobRegAlg Rs) e (leftEndProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x)) = e)
    (i j : Cs.X centreSortJ) (ha : ∃ a ∈ chartDomain Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e i j, pieceChartN Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x) a ≠ 0)
    (hin : ∀ K : CutSignedCoords (cutLiftCalc Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs e),
      CutSignedPairInputs Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs K x i j Yc.hostDB) :
    ∀ K : CutSignedCoords (cutLiftCalc Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs e),
      CutPieceSignedReading Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs K x e i j Yc.hostDB :=
  fun K => cutPieceSignedReading_of_pairInputs Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs K x i j
    (hostDB_pos Yc) (hin K)

/-- The residual dimension of a cell is the dimension of the vacuum of its fine cut. -/
theorem hostDB_eq_jFineCut_vacuum : ((Yc.jFineCut.vacuum.V.dB : ℝ) : ℂ) = (Yc.hostDB : ℂ) := by
  rw [← Yc.hostDB_eq_fineCut Yc.jFineCut Yc.cellPadUnit_nonempty]
  push_cast
  rfl

set_option maxHeartbeats 1600000 in
/-- **The signed reading of the algebra of a cut piece at a cell, from the printed inputs at the cut**
(Lemma 15.72(ii)): at a cut `e ≤ sp′` in `𝒞` and numbered summands `i`, `j` at one place of `𝒪`, with the right closure `d L_(sp′)` of the piece and
the closed Gram of the cut chart a multiple of the projection of the domain. -/
theorem cutPieceSignedReading_cell_of_rest (x : Cs.X pieceSort) {e : Fin k → ℂ} (hc : IsNumCentralProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e)
    (hC : InNumberedC Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
      (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) Rs O e)
    (hle : regAlgProd (frobRegAlg Rs) e (leftEndProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x)) = e)
    (i j : Cs.X centreSortJ)
    (hR : SymPlGH.Evaluation.Odd.Codes.ptrR (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x) =
      (Yc.hostDB : ℂ) • leftMulR (frobRegAlg Rs) (leftEndProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs
        (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x)))
    {γ : ℂ} (hgr : chartClosedGram (chartSliceArray (chartSlices Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc))
      (leftCut Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e
        (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x)) =
      γ • chartDomainProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e i j)
    (hpl : ∃ l r : Fin (O.n + 2), O.sort l = false ∧ O.sort r = true ∧
      CutSummandAtPlace Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs O e i l r ∧
      CutSummandAtPlace Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs O e j l r)
    :
    ∀ K : CutSignedCoords (cutLiftCalc Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs e),
      CutPieceSignedReading Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs K x e i j Yc.hostDB :=
  fun K => cutPieceSignedReading_of_printed Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs
    hc hC K x i j (hostDB_pos Yc) Yc.jFineCut (hostDB_eq_jFineCut_vacuum Yc) (pairBalanced_of_place Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs hc hC i j hpl) hle hR hgr

end SymPlGH.Paper.Section15Steps
