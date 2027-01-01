module

public import SymPlGH.Paper.Section15Lemma1574Read
public import SymPlGH.Paper.Section15Lemma1574Reach
public import SymPlGH.Paper.Section15Lemma1572PrintedStubs

/-! Both closures of a single piece at the two actual cuts. -/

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
  (hper : 2 < period) (Hg : CellLetterData Yc Yc.gradeWordCode Yc.gradeLetterPasses)
  (Hz : CellLetterData Yc (zWordCode Yc) (centreLetterPasses Yc)) (comp : Fin 2 → CellSortCode Yc) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, CellDiagData Yc (Yc.cellSorts Hg Hz comp (.comp j)).K (Yc.cellSorts Hg Hz comp (.comp j)).Pw (kc j))
  (Lc : CrossLaws (cellCodes Yc (Yc.sortsLeftD hper (Yc.cellSorts Hg Hz comp) kc Dd)))
  (a₀ : Fin (centreCutBlocks (FineCut.centreCutCopiesAt Yc.jFineCut)).r)
  {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ} (hpc : IsPlace Yc.M bundleSort pc)
  {Cs : (jointFamily Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
    hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k) (O : OuterOpening (shoreFamily Yc.M))


include Hg Hz comp kc Dd Lc a₀ in
/-- A single target cut works for all choices of signed coordinates. -/
theorem cutPieceTraceBoth_cell (x : Cs.X pieceSort) {e : Fin k → ℂ} (hc : IsNumCentralProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e)
    (hC : InNumberedC Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
      (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) Rs O e)
    (hdiag : ClosedDiagramsScalarOn Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e)
    (hle : regAlgProd (frobRegAlg Rs) e (leftEndProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x)) = e)
    (i j : Cs.X centreSortJ) (ha : ∃ a ∈ chartDomain Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e i j, pieceChartN Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x) a ≠ 0) :
    ∃ f, WordChain Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs O [x] e f ∧
      ∀ K : CutSignedCoords (cutLiftCalc Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs e),
        CutPieceTraceBoth Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs K x e f i j Yc.hostDB := by
  have he := numberedCutUnder_of_scalar74 Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs O hc hC hdiag
    (chart_active_e_ne_zero Yc hpc Rs x i j ha)
  obtain ⟨f,hch⟩ := wordChain_singleton_of_end Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs O x
    (leftRightAt_cell Yc hper Hg Hz comp kc Dd Lc a₀ hpc Rs O x)
    (rightLeftAt_cell Yc hper Hg Hz comp kc Dd Lc a₀ hpc Rs O x) he hle
  refine ⟨f,hch,fun K => cutPieceTraceBoth_of_chain Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs O x
    (hostDB_ne_zero_cell Yc) (ptrR_pieceProj_cell Yc hper Hg Hz comp kc Dd Lc a₀ hpc Rs)
    (ptrL_pieceProj_cell Yc hper Hg Hz comp kc Dd Lc a₀ hpc Rs) hch K i j ?_⟩
  exact cutPieceSignedReading_cell Yc hper Hg Hz comp kc Dd Lc a₀ hpc Rs O x hc hC hdiag hle i j ha K


end SymPlGH.Paper.Section15Steps

