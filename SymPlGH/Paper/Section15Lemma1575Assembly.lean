module

public import SymPlGH.Paper.Section15Lemma1575AssemblyFamily
public import SymPlGH.Paper.Section15Lemma1572ClauseFiveCell
public import SymPlGH.Paper.Section15PiecesChartOnActiveRange
public import SymPlGH.Paper.Section15Lemma1575CellInputs
public import SymPlGH.Paper.Section15Lemma1572CellTheta

/-!
# Lemma 15.75 (T2): transport along a string, at a cell

At a cell of the odd route (a place and a component of the unit), at the family of Lemma 15.67(a) with one numbering
adjoined, over `ℂ`.

* `pieceChart_active_cell`: at every cut `e` of `𝒞` below the left end projection of a piece with `eG ≠ 0`, an active
  pair of numbered summands with the dimension of Step 8 and the Gram scalar on its domain;
* `pieceChartOnto_cell`: the chart of every cut piece is onto its algebra ((15.chartonto));
* `lemma_15_75_printedFamily`: **Lemma 15.75 (T2)** for a string of pieces running from a minimal realisable central
  projection `k₀`, at the cuts `e ≤ k₀` and `ẽ` with `e T₁ = T₁ ẽ ≠ 0`: (T2a) to (T2e).

Paper: Lemma 15.75 (T2); Lemma 15.72(ii).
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
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

open SymPlGH.Paper.Section15 SymPlGH.Evaluation.Odd.Record.RNatCell

variable {q₀ : ℕ} {P : Presentation q₀ q₀} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S₀ : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Yc : RNatCell S₀ C finite)
  (hper : 2 < period) (Hg : CellLetterData Yc Yc.gradeWordCode Yc.gradeLetterPasses)
  (Hz : CellLetterData Yc (zWordCode Yc) (centreLetterPasses Yc)) (comp : Fin 2 → CellSortCode Yc) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, CellDiagData Yc (Yc.cellSorts Hg Hz comp (.comp j)).K (Yc.cellSorts Hg Hz comp (.comp j)).Pw (kc j))

namespace Lemma1575Stubs

include hper in
/-- **An active pair of numbered summands at a cut piece of a cell** (Lemma 15.72, Step 8, at the signed coordinates):
for a cut `e` of `𝒞` below the left end projection of a piece with `eG ≠ 0`, numbered summands `i`, `j` with the chart
not vanishing on the domain `𝖠` at `(i, j)`, the dimension `d² tr L_e` of `𝖠`, `d` the residual dimension, and the Gram of
Step 8 scalar on `𝖠`. -/
theorem pieceChart_active_cell {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ} (hpc : IsPlace Yc.M bundleSort pc)
    {Cs : (jointFamily Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
      hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k) (O : OuterOpening (shoreFamily Yc.M)) (x : Cs.X pieceSort)
    (e : Fin k → ℂ)
    (he : IsNumberedCutUnder Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
      (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) Rs O
      (leftEndProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x)) e)
    (hne : leftCut Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x) ≠ 0) :
    ∃ i j : Cs.X centreSortJ,
      (Module.finrank ℂ (chartDomain Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e i j) : ℂ) =
          (Yc.hostDB : ℂ) ^ 2 * Matrix.trace (leftMulR (frobRegAlg Rs) e) ∧
      (∃ c : ℂ, ∀ a ∈ chartDomain Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e i j,
        star a ⬝ᵥ pieceChartGram₀ Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x *ᵥ a = c * (star a ⬝ᵥ a)) ∧
      ∃ a ∈ chartDomain Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e i j, pieceChartN Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x) a ≠ 0 := by
  have hc : IsNumCentralProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e :=
    ⟨he.1.1, he.2.2.1, he.2.1⟩
  obtain ⟨i, j, ha⟩ := pieceChartDomain_active Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
    Yc.lxfer hpc Rs x hc he.1 hne
  have hagree := wordRight_eq_wordLeft_of_inNumberedC Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive
    Yc.d.conjMirror Yc.lxfer hpc Rs he.1
  let K : CutSignedCoords (cutLiftCalc Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc
      hper Rs e) :=
    SignedCoordsAt.cutSignedCoords_printed Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
      hpc hper Rs ⟨e, hc, hagree⟩ O he he.2.2.2.2.1
  obtain ⟨hdim, hgram, -⟩ := chart_dual_local_facts Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
    Yc.lxfer hpc hper Rs O (hostDB_pos Yc) Yc.jFineCut (hostDB_eq_jFineCut_vacuum Yc)
    (zeroAlgTheta_isLiftMap_holds Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper
      Rs O) x hc he.1 i j ha K
  exact ⟨i, j, hdim, hgram, ha⟩

end Lemma1575Stubs

/-- **The chart of every cut piece of a cell is onto its algebra** ((15.chartonto), Lemma 15.72(ii)), at every cut of
`𝒞` below the left end projection of the piece: from the two closures of the piece (Lemma 15.69) and an active pair
of numbered summands (`pieceChartN_bijOn_of_active`). -/
theorem pieceChartOnto_cell {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ} (hpc : IsPlace Yc.M bundleSort pc)
    (L : CrossLaws (cellCodes Yc (Yc.sortsLeftD hper (Yc.cellSorts Hg Hz comp) kc Dd)))
    (a : Fin (centreCutBlocks (FineCut.centreCutCopiesAt Yc.jFineCut)).r)
    {Cs : (jointFamily Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
      hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k) (O : OuterOpening (shoreFamily Yc.M)) :
    PieceChartOnto Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs O := by
  intro x e he hne T hT
  obtain ⟨i, j, hd, hs, ha⟩ := Lemma1575Stubs.pieceChart_active_cell Yc hper hpc Rs O x e he hne
  obtain ⟨-, -, hon, -⟩ := pieceChartN_bijOn_of_active Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x ⟨he.1.1, he.2.2.1, he.2.1⟩ he.1 i j
    (rightEndProj_spec Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs _).2.1
    (ptrR_pieceProj_cell Yc hper Hg Hz comp kc Dd L a hpc Rs x) (ptrL_pieceProj_cell Yc hper Hg Hz comp kc Dd L a hpc Rs x) he.2.2.2.1 hd hs ha
  obtain ⟨b, -, hb⟩ := hon T hT
  exact ⟨b, hb⟩

/-- **Lemma 15.75 (T2) transport along a string** at a cell, the lifts taken at all places. Let `T₁` be a string of
pieces running from a minimal realisable central projection `k₀`, and `e T₁ = T₁ ẽ ≠ 0` for cuts `e ≤ k₀` and `ẽ` of
`𝒞` below the projection reached, as in (T1). Then:
(T2a) for every map `g` of the lifts the transport `tp_{T₁}(g) ẽ`, with
`R_{X′,T₁}(g ⊗ 1) = (1_{T₁} ⊗ tp_{T₁}(g)) R_{X,T₁}` on `e X^♮ ⊗_𝒩 T₁`, exists, is unique and is the cut by `ẽ` of a map
of the lifts;
(T2b) it is a bijection from the maps of the calculus at `e` onto those at `ẽ`, with the transport along the dual string
as its inverse, respecting sums, composition, products over `𝒩` and adjoints, and made letter by letter;
(T2c) it keeps the numbers, the lifted maps and the numbered summands of the lift of `𝔄`;
(T2d) it is the identity when `ẽ = e` and a transparent map from `𝒩` into `T₁` does not vanish on `e`;
(T2e) the coordinates at `e` carried by the transport are signed coordinates at `ẽ`, and the chart of a string from `k₀`
is an isomorphism of algebras onto the operators of `eT` commuting with the right action. -/
theorem lemma_15_75_printedFamily (L : CrossLaws (cellCodes Yc (Yc.sortsLeftD hper (Yc.cellSorts Hg Hz comp) kc Dd)))
    (a : Fin (centreCutBlocks (FineCut.centreCutCopiesAt Yc.jFineCut)).r)
    {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ} (hpc : IsPlace Yc.M bundleSort pc)
    {Cs : (jointFamily Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
      hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k) (O : OuterOpening (shoreFamily Yc.M))
    (Lw : List (Cs.X pieceSort × (Fin k → ℂ))) {k₀ : Fin k → ℂ}
    (hk₀ : MinimalRealisableCentralProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs k₀)
    (hL : (printedCuts Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs).StringRuns (MinimalRealisableCentralProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs) k₀
      (Lw.map fun p => (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs p.1, p.2))) :
    ∀ e f, IsNumberedCutUnder Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
        (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) Rs O k₀ e →
      IsNumberedCutUnder Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
        (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) Rs O
        (CutAlgebra.stringEnd k₀ (Lw.map fun p => (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs p.1, p.2))) f →
      (leftMulR (frobRegAlg Rs) e ⊗ₖ (1 : Matrix (strType q₀ (doubledWord (Lw.map Prod.fst).length))
          (strType q₀ (doubledWord (Lw.map Prod.fst).length)) ℂ)) *
          pieceString Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs (Lw.map Prod.fst) =
        pieceString Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs (Lw.map Prod.fst) *
          numRightString Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs (Lw.map Prod.fst).length f →
      pieceString Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs (Lw.map Prod.fst) * numRightString Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs (Lw.map Prod.fst).length f ≠ 0 →
      T2Clauses Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs O (Lw.map Prod.fst) k₀
        (CutAlgebra.stringEnd k₀ (Lw.map fun p => (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs p.1, p.2))) e f :=
  lemma_15_75_of_pieceInputs Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs O (leftRightAt_cell Yc hper Hg Hz comp kc Dd L a hpc Rs O)
    (rightLeftAt_cell Yc hper Hg Hz comp kc Dd L a hpc Rs O) (hostDB_pos Yc)
    (ptrR_pieceProj_cell Yc hper Hg Hz comp kc Dd L a hpc Rs) (ptrL_pieceProj_cell Yc hper Hg Hz comp kc Dd L a hpc Rs)
    (pieceChartOnto_cell Yc hper Hg Hz comp kc Dd hpc L a Rs O)
    (chartDual_inputs_cell Yc hper Hg Hz comp kc Dd L a hpc Rs O).1 (chartDual_inputs_cell Yc hper Hg Hz comp kc Dd L a hpc Rs O).2
    Lw hk₀ (by exact hL)

end SymPlGH.Paper.Section15Steps
