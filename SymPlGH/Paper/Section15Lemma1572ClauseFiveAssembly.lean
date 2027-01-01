module

public import SymPlGH.Paper.Section15Lemma1575Assembly
public import SymPlGH.Paper.Section15Lemma1572ClauseFiveStubs
public import SymPlGH.Paper.Section15PiecesT3_1572PrintedFinal

/-!
# Lemma 15.72(v) at the cells

At a cell of the odd route (a place and a component of the unit), at the family of Lemma 15.67(a) with one numbering
adjoined, over `ℂ`.

* `lemma_15_72_v_printed`: **Lemma 15.72(v)**: (T1), (T2) and (T3) for the cuts of `𝒞`.

Paper: Lemma 15.72(v); Lemmas 15.74, 15.75 and 15.76.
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

section Cell

open SymPlGH.Paper.Section15 SymPlGH.Evaluation.Odd.Record.RNatCell

variable {q₀ : ℕ} {P : Presentation q₀ q₀} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S₀ : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Yc : RNatCell S₀ C finite)
  (hper : 2 < period) (Hg : CellLetterData Yc Yc.gradeWordCode Yc.gradeLetterPasses)
  (Hz : CellLetterData Yc (zWordCode Yc) (centreLetterPasses Yc)) (comp : Fin 2 → CellSortCode Yc) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, CellDiagData Yc (Yc.cellSorts Hg Hz comp (.comp j)).K (Yc.cellSorts Hg Hz comp (.comp j)).Pw (kc j))

/-- **Lemma 15.72(v)** at a cell, the lifts taken at all places: for a string `T₁` of pieces running from a minimal
realisable central projection `k₀`, (T1) every cut `e ≤ k₀` of `𝒞` has exactly one cut `ẽ` below the projection
reached with `e T₁ = T₁ ẽ ≠ 0`, `e ↦ ẽ` a bijection of the cuts; (T2) the transport along `T₁`; (T3) the insertion
of labelled arcs. -/
theorem lemma_15_72_v_printed (L : CrossLaws (cellCodes Yc (Yc.sortsLeftD hper (Yc.cellSorts Hg Hz comp) kc Dd)))
    (a : Fin (centreCutBlocks (FineCut.centreCutCopiesAt Yc.jFineCut)).r)
    {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ} (hpc : IsPlace Yc.M bundleSort pc)
    {Cs : (jointFamily Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
      hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k) (O : OuterOpening (shoreFamily Yc.M))
    (Lw : List (Cs.X pieceSort × (Fin k → ℂ))) {k₀ : Fin k → ℂ}
    (hk₀ : MinimalRealisableCentralProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
      hpc hper Rs k₀)
    (hL : (printedCuts Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs).StringRuns
      (MinimalRealisableCentralProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc
        hper Rs) k₀
      (Lw.map fun p => (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs
        p.1, p.2))) :
    type_of% (lemma_15_74_printed_of_leftright Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
      Yc.lxfer hpc hper Rs O (leftRightAt_cell Yc hper Hg Hz comp kc Dd L a hpc Rs O)
      (rightLeftAt_cell Yc hper Hg Hz comp kc Dd L a hpc Rs O)
      (hostDB_ne_zero_cell Yc)
      (ptrR_pieceProj_cell Yc hper Hg Hz comp kc Dd L a hpc Rs) Lw hk₀ (by exact hL)) ∧
    type_of% (lemma_15_75_printedFamily Yc hper Hg Hz comp kc Dd L a hpc Rs O Lw hk₀ (by exact hL)) ∧
    Lemma1576Printed Yc hper hpc Rs O Lw k₀ :=
  ⟨lemma_15_74_printed_of_leftright Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
      Yc.lxfer hpc hper Rs O (leftRightAt_cell Yc hper Hg Hz comp kc Dd L a hpc Rs O)
      (rightLeftAt_cell Yc hper Hg Hz comp kc Dd L a hpc Rs O)
      (hostDB_ne_zero_cell Yc)
      (ptrR_pieceProj_cell Yc hper Hg Hz comp kc Dd L a hpc Rs) Lw hk₀ (by exact hL),
    lemma_15_75_printedFamily Yc hper Hg Hz comp kc Dd L a hpc Rs O Lw hk₀ (by exact hL),
    lemma_15_76_printed_cells Yc hper Hg Hz comp kc Dd L a hpc Rs O Lw hk₀ hL⟩

end Cell

end SymPlGH.Paper.Section15Steps
