module

public import SymPlGH.Paper.Section15Lemma1574Cell
public import SymPlGH.Paper.Section15CountsFull
public import SymPlGH.Paper.Section15Lemma1572PrintedStubs
public import SymPlGH.Paper.Section15CentreSummandNonempty

/-!
# Lemma 15.74 ((T1) cuts go to cuts) at every cell

At every cell of every support pair of a two-power cyclic presentation of finite type with conjugation roots, at the
codes of the cell on the whole bundles with their cross laws (`cellsJ_crossLaws`), at the family of Lemma 15.67(a)
with one numbering adjoined, at every place:

* `lemma_15_74_printed_full_both`: **Lemma 15.74**: for minimal realisable central projections `k₀` and a string `T₁` of pieces
  running from `k₀`, every cut `e ≤ k₀` has exactly one cut `ẽ` below the projection reached with `e T₁ = T₁ ẽ ≠ 0`,
  and `e ↦ ẽ` is a bijection of the cuts; and for one piece and a cut `e` below its left end projection, the closures
  of an operator of the cut piece from the right and by the cups of the piece are read as the trace of its matrix in
  the signed coordinates at `e`.

Paper: Lemma 15.74.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Assembly.OuterJoin
open SymPlGH.Paper.Section15 SymPlGH.Evaluation.Odd.Record.RNatCell
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **Lemma 15.74** ((T1) cuts go to cuts), at every cell, at the codes of the cell with their cross laws, at the
family of Lemma 15.67(a) with one numbering `𝒩` adjoined, at every place, every resolution `Rs` and opening `O`.
(a) For a minimal realisable central projection `k₀` and a string `T₁` of pieces that runs from `k₀`, every cut
`e ≤ k₀` of `𝒞` has exactly one cut `ẽ` below the projection `k` reached with `e T₁ = T₁ ẽ ≠ 0`, and `e ↦ ẽ` is a
bijection from the cuts below `k₀` onto the cuts below `k`.
(b) For one piece `Y` (the label `x`) and a cut `e` below its left end projection (a realisable central projection of
`𝒞` on which the closed diagrams are scalars), in every signed coordinates `K` at `e` the algebra of the cut piece is
read as `End(ℂ^{p|q})`, `p + q = d`, and both the closure from the right of an operator of the cut piece and its
closure on the target cut from the left are read as the trace of its matrix in these coordinates. -/
theorem lemma_15_74_printed_full_both :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
      {pc : CodeFamily.Tup (shoreFamily cell.M) bundleSort → ℂ} (hpc : IsPlace cell.M bundleSort pc)
      {Cs : (jointFamily cell.lxfer (partCFamily cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d.conjMirror hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k)
      (O : OuterOpening (shoreFamily cell.M)),
      (∀ (Lw : List (Cs.X pieceSort × (Fin k → ℂ))) {k₀ : Fin k → ℂ},
        MinimalRealisableCentralProj cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d.conjMirror cell.lxfer hpc (two_lt_two_pow hs) Rs k₀ →
        (printedCuts cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d.conjMirror cell.lxfer hpc Rs).StringRuns (MinimalRealisableCentralProj cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d.conjMirror cell.lxfer hpc (two_lt_two_pow hs) Rs) k₀
          (Lw.map fun p => (pieceProj cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d.conjMirror cell.lxfer hpc Rs p.1, p.2)) →
        (∀ e, IsNumberedCutUnder cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d.conjMirror cell.lxfer (partCFamily cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d.conjMirror hpc) Rs O k₀ e →
          ∃! e', IsNumberedCutUnder cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d.conjMirror cell.lxfer (partCFamily cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d.conjMirror hpc) Rs O (CutAlgebra.stringEnd k₀ (Lw.map fun p => (pieceProj cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d.conjMirror cell.lxfer hpc Rs p.1, p.2))) e' ∧
            (leftMulR (frobRegAlg Rs) e ⊗ₖ (1 : Matrix (strType q (doubledWord (Lw.map Prod.fst).length)) (strType q (doubledWord (Lw.map Prod.fst).length)) ℂ)) * pieceString cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d.conjMirror cell.lxfer hpc Rs (Lw.map Prod.fst) = pieceString cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d.conjMirror cell.lxfer hpc Rs (Lw.map Prod.fst) * numRightString cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d.conjMirror cell.lxfer hpc Rs (Lw.map Prod.fst).length e' ∧
            pieceString cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d.conjMirror cell.lxfer hpc Rs (Lw.map Prod.fst) * numRightString cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d.conjMirror cell.lxfer hpc Rs (Lw.map Prod.fst).length e' ≠ 0) ∧
        ∃ φ : {e // IsNumberedCutUnder cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d.conjMirror cell.lxfer (partCFamily cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d.conjMirror hpc) Rs O k₀ e} ≃ {e' // IsNumberedCutUnder cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d.conjMirror cell.lxfer (partCFamily cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d.conjMirror hpc) Rs O (CutAlgebra.stringEnd k₀ (Lw.map fun p => (pieceProj cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d.conjMirror cell.lxfer hpc Rs p.1, p.2))) e'},
          ∀ e, (leftMulR (frobRegAlg Rs) e.1 ⊗ₖ (1 : Matrix (strType q (doubledWord (Lw.map Prod.fst).length)) (strType q (doubledWord (Lw.map Prod.fst).length)) ℂ)) * pieceString cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d.conjMirror cell.lxfer hpc Rs (Lw.map Prod.fst) = pieceString cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d.conjMirror cell.lxfer hpc Rs (Lw.map Prod.fst) * numRightString cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d.conjMirror cell.lxfer hpc Rs (Lw.map Prod.fst).length (φ e).1) ∧
      ∀ (x : Cs.X pieceSort) {e : Fin k → ℂ}, IsNumCentralProj cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d.conjMirror cell.lxfer hpc Rs e →
        InNumberedC cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d.conjMirror cell.lxfer (partCFamily cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d.conjMirror hpc) Rs O e →
        ClosedDiagramsScalarOn cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d.conjMirror cell.lxfer hpc Rs e →
        regAlgProd (frobRegAlg Rs) e (leftEndProj cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d.conjMirror cell.lxfer hpc Rs (pieceProj cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d.conjMirror cell.lxfer hpc Rs x)) = e →
        ∀ i j : Cs.X centreSortJ,
          (∃ a ∈ chartDomain cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d.conjMirror cell.lxfer hpc Rs e i j, pieceChartN cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d.conjMirror cell.lxfer hpc Rs e (pieceProj cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d.conjMirror cell.lxfer hpc Rs x) a ≠ 0) →
          ∃ f, WordChain cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d.conjMirror cell.lxfer hpc Rs O [x] e f ∧
            ∀ K : CutSignedCoords (cutLiftCalc cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d.conjMirror cell.lxfer hpc (two_lt_two_pow hs) Rs e),
              CutPieceSignedReading cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d.conjMirror cell.lxfer hpc (two_lt_two_pow hs) Rs K x e i j cell.hostDB ∧
              CutPieceTraceBoth cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d.conjMirror cell.lxfer hpc (two_lt_two_pow hs) Rs K x e f i j cell.hostDB := by
  intro q P Rp D s C hs finite roots pair _ _ S cell pc hpc Cs k Rs O
  obtain ⟨a⟩ := Lemma1517Stubs.RNatCell.centreSummand_nonempty cell
  refine ⟨fun Lw k₀ hk₀ hL => ?_, fun x e hc hC hdiag hle i j ha => ?_⟩
  · exact lemma_15_74_printed_of_leftright cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d.conjMirror cell.lxfer hpc (two_lt_two_pow hs) Rs O
      (leftRightAt_cell cell (two_lt_two_pow hs) cell.gradeLetterDataOld cell.centreLetterDataOld (jCutCompEvery jCutDataEvery C hs finite roots pair S cell) (cellsJWholeDiag C hs finite roots pair S cell).1 (cellsJWholeDiag C hs finite roots pair S cell).2.1 (cellsJ_crossLaws C hs finite roots pair S cell) a hpc Rs O) (rightLeftAt_cell cell (two_lt_two_pow hs) cell.gradeLetterDataOld cell.centreLetterDataOld (jCutCompEvery jCutDataEvery C hs finite roots pair S cell) (cellsJWholeDiag C hs finite roots pair S cell).1 (cellsJWholeDiag C hs finite roots pair S cell).2.1 (cellsJ_crossLaws C hs finite roots pair S cell) a hpc Rs O)
      (hostDB_ne_zero_cell cell) (ptrR_pieceProj_cell cell (two_lt_two_pow hs) cell.gradeLetterDataOld cell.centreLetterDataOld (jCutCompEvery jCutDataEvery C hs finite roots pair S cell) (cellsJWholeDiag C hs finite roots pair S cell).1 (cellsJWholeDiag C hs finite roots pair S cell).2.1 (cellsJ_crossLaws C hs finite roots pair S cell) a hpc Rs) Lw hk₀ hL
  · obtain ⟨f,hchain,hread⟩ := cutPieceTraceBoth_cell cell (two_lt_two_pow hs) cell.gradeLetterDataOld cell.centreLetterDataOld (jCutCompEvery jCutDataEvery C hs finite roots pair S cell) (cellsJWholeDiag C hs finite roots pair S cell).1 (cellsJWholeDiag C hs finite roots pair S cell).2.1 (cellsJ_crossLaws C hs finite roots pair S cell) a hpc Rs O x hc hC hdiag hle i j ha
    exact ⟨f,hchain,fun K => ⟨cutPieceSignedReading_cell cell (two_lt_two_pow hs) cell.gradeLetterDataOld cell.centreLetterDataOld (jCutCompEvery jCutDataEvery C hs finite roots pair S cell) (cellsJWholeDiag C hs finite roots pair S cell).1 (cellsJWholeDiag C hs finite roots pair S cell).2.1 (cellsJ_crossLaws C hs finite roots pair S cell) a hpc Rs O x hc hC hdiag hle i j ha K, hread K⟩⟩


end SymPlGH.Paper.Section15Steps


