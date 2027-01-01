module

public import SymPlGH.Paper.Section15Lemma1572PrintedFull
public import SymPlGH.Paper.Section15Lemma1571ClosedScalar
public import SymPlGH.Paper.Section15PiecesChartCanonical
public import SymPlGH.Paper.Section15Lemma1574Cell
public import SymPlGH.Paper.Section15RootsPresentation

/-! Lemma 15.72 with the closed diagrams hypothesis of Step 8 and both closure directions at cuts. -/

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
  SymPlGH.Algebra.SuperStar
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid


open SymPlGH.Paper.Section15 SymPlGH.Evaluation.Odd.Record.RNatCell

section Cell

variable {q₀ : ℕ} {P : Presentation q₀ q₀} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S₀ : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Yc : RNatCell S₀ C finite)
  (hper : 2 < period)
  {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ} (hpc : IsPlace Yc.M bundleSort pc)
  {Cs : (jointFamily Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
    hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k) (O : OuterOpening (shoreFamily Yc.M))

set_option quotPrecheck false in
set_option hygiene false in
local notation "NCP" => IsNumCentralProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
  hpc Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "InC" => InNumberedC Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
  (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) Rs O

set_option quotPrecheck false in
set_option hygiene false in
local notation "CLS" => ClosedLiftDiagramsScalarOn Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "GG" => pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "LCt" => leftCut Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "SPL" => leftEndProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "SPR" => rightEndProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc
  Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "Dom" => chartDomain Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "ChN" => pieceChartN Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "CPA" => cutPieceAlgebra Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
  hpc Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "Kc" => cutLiftCalc Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc
  hper Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "U₀" => bundleJointCarrier Yc.lxfer
  (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc)
  (zeroAlgPairBundle Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "MinR" => MinimalRealisableCentralProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive
  Yc.d.conjMirror Yc.lxfer hpc hper Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "CutU" => IsNumberedCutUnder Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
  Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) Rs O

set_option quotPrecheck false in
set_option hygiene false in
local notation "Runs" => (printedCuts Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc
  Rs).StringRuns (MinimalRealisableCentralProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
    Yc.lxfer hpc hper Rs)

set_option quotPrecheck false in
set_option hygiene false in
local notation "PStr" => pieceString Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "NRS" => numRightString Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
  hpc Rs


/-- The actual multiplication, unit and star, with the same rank and trace reading. -/
def Clause1572Canonical (x : Cs.X pieceSort) (e : Fin k → ℂ) : Prop :=
  Nonempty (CutSignedCoords (Kc e)) ∧
  ∃ i j : Cs.X centreSortJ,
    (∀ a ∈ Dom e i j, ChN e (GG x) a ∈ CPA e (GG x)) ∧
    Set.InjOn (ChN e (GG x)) (Dom e i j) ∧
    (∀ T ∈ CPA e (GG x), ∃ a ∈ Dom e i j, ChN e (GG x) a = T) ∧
    PieceChartCanonical Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x e ∧
    (∃ u ∈ Dom e i j, ChN e (GG x) u = LCt e (GG x) ∧
      (∀ v ∈ Dom e i j, ChN e (GG x) v = LCt e (GG x) → v = u) ∧
      0 < (Yc.hostDB : ℂ) * Matrix.trace (leftMulR (frobRegAlg Rs) e) / (star u ⬝ᵥ u) ∧
      unitNormedInner (Yc.hostDB : ℂ) (Matrix.trace (leftMulR (frobRegAlg Rs) e)) u u u =
        (Yc.hostDB : ℂ) * Matrix.trace (leftMulR (frobRegAlg Rs) e) ∧
      ∀ a ∈ Dom e i j, ∀ b ∈ Dom e i j, pieceOpInner (ChN e (GG x) a) (ChN e (GG x) b) =
        unitNormedInner (Yc.hostDB : ℂ) (Matrix.trace (leftMulR (frobRegAlg Rs) e)) u a b) ∧
    ∀ K : CutSignedCoords (Kc e),
      CutPieceSignedReadingRank Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper
        Rs K x e i j Yc.hostDB


/-- The two assertions about any central projection satisfying Step 8. -/
def Clauses1572Closed : Prop :=
  ∀ (x : Cs.X pieceSort) (e : Fin k → ℂ), NCP e → InC e → CLS e →
    regAlgProd (frobRegAlg Rs) e (SPL (GG x)) = e → LCt e (GG x) ≠ 0 →
    (∃ f, NCP f ∧ regAlgProd (frobRegAlg Rs) f (rightEndProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs (GG x)) = f ∧
      LCt e (GG x) = rightCut Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs f (GG x)) ∧
    Clause1572Canonical Yc hper hpc Rs x e

variable (Hg : CellLetterData Yc Yc.gradeWordCode Yc.gradeLetterPasses)
  (Hz : CellLetterData Yc (zWordCode Yc) (centreLetterPasses Yc)) (comp : Fin 2 → CellSortCode Yc) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, CellDiagData Yc (Yc.cellSorts Hg Hz comp (.comp j)).K (Yc.cellSorts Hg Hz comp (.comp j)).Pw (kc j))
  (Lc : CrossLaws (cellCodes Yc (Yc.sortsLeftD hper (Yc.cellSorts Hg Hz comp) kc Dd)))
  (a₀ : Fin (centreCutBlocks (FineCut.centreCutCopiesAt Yc.jFineCut)).r)

set_option maxHeartbeats 4000000 in
include Hg Hz comp kc Dd Lc a₀ in
theorem clauses1572Closed_cell : Clauses1572Closed Yc hper hpc Rs O := by
  intro x e hc hC hdiag hle hne
  obtain ⟨i,j,ha⟩ := pieceChartDomain_active Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x hc hC hne
  let E : SignedCoordsAt.LiftCut Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs :=
    ⟨e, hc, chart_word_agree_of_inNumberedC Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs O hC⟩
  let K : CutSignedCoords (Kc e) := cutSignedCoords_of_printed_closed Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs E hdiag
    (chart_active_e_ne_zero Yc hpc Rs x i j ha)
  have hK : Nonempty (CutSignedCoords (Kc e)) := ⟨K⟩
  have hΘ := zeroAlgTheta_isLiftMap_holds Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs O
  have hA := chart_dual_local_facts Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs O
    (hostDB_pos Yc) Yc.jFineCut (hostDB_eq_jFineCut_vacuum Yc) hΘ x hc hC i j ha K
  have hR := ptrR_pieceProj_cell Yc hper Hg Hz comp kc Dd Lc a₀ hpc Rs x
  have hL := ptrL_pieceProj_cell Yc hper Hg Hz comp kc Dd Lc a₀ hpc Rs x
  have hsp := rightEndProj_spec Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs (GG x)
  obtain ⟨h1, h2, h3, h4, _, _⟩ := cutPiece_chart_physical Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x hc hC i j hsp.2.1
    hR hL hle hA.1 hA.2.1 ha
  constructor
  · refine lemma_15_72_i_of_counts Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x hsp hc hle
      (pieceLabelProjections Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs) (Yc.hostDB : ℂ) hR hL
      (pieceChartOn Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e (GG x) (Dom e i j)) ?_ ?_ hA.1
    · exact fun a b h => Subtype.ext (h2 a.2 b.2 h)
    · exact fun a => h1 a a.2
  have h5 := pieceChartN_canonical Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs hc hC x
  have h6 := fun K' => chart_dual_local_reading Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs O
    (hostDB_pos Yc) Yc.jFineCut (hostDB_eq_jFineCut_vacuum Yc) hΘ x hc hC i j ha K' hle hR hL
  -- the unit of `𝖠`: the element sent to the identity of the cut piece
  obtain ⟨u₀, -, hu₀⟩ := pieceChartN_unit_exists Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
    Yc.lxfer hpc Rs (leftCut_pieceProj_idem Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
      hpc Rs hc x)
  have hLC : LCt e (GG x) ∈ CPA e (GG x) := by
    rw [← hu₀]
    exact pieceChartN_mem_cutPieceAlgebra Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
      hpc Rs hc x (pieceProj_numRight_comm Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
        hpc Rs x) _
  obtain ⟨u, hu, hchu⟩ := h3 _ hLC
  obtain ⟨c, hcpos, hgr⟩ := h4
  have hu0 : star u ⬝ᵥ u ≠ 0 := by
    intro h0
    have hz : u = 0 := dotProduct_star_self_eq_zero.mp h0
    apply hne
    rw [← hchu, hz, map_zero]
  -- the closure of the identity of the cut piece is `d e`
  have hherm : (LCt e (GG x))ᴴ = LCt e (GG x) := by
    unfold leftCut
    rw [Matrix.conjTranspose_mul, pieceProj_herm, numLeft_pieceProj_comm]
    unfold numLeft
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, frobRegAlg_leftMulR_adj, hc.2.2]
  have htr : Matrix.trace ((LCt e (GG x))ᴴ * LCt e (GG x)) =
      (Yc.hostDB : ℂ) * Matrix.trace (leftMulR (frobRegAlg Rs) e) := by
    rw [hherm, leftCut_pieceProj_idem Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs hc x,
      piece_trace_leftCut x hR e, ← leftMulR_regAlgProd _ (frobRegAlg_assoc Rs), hle]
  have hcu : c = (Yc.hostDB : ℂ) * Matrix.trace (leftMulR (frobRegAlg Rs) e) / (star u ⬝ᵥ u) := by
    have h := hgr u hu u hu
    rw [hchu, htr] at h
    rw [h, mul_div_cancel_right₀ _ hu0]
  refine ⟨hK, i, j, h1, h2, h3, h5, ⟨u, hu, hchu, fun v hv hv' => h2 hv hu (hv'.trans hchu.symm), hcu ▸ hcpos,
    unitNormedInner_unit _ _ hu0, fun a ha' b hb => ?_⟩, fun K => cutPieceSignedReadingRank_of Yc.M Yc.xfer Yc.roots
      Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs K x e i j Yc.hostDB (h6 K)⟩
  rw [pieceOpInner_eq_trace, hgr a ha' b hb, hcu]
  rfl


/-- All five clauses together with the Step 8 scope of (i) and (ii), and both
directions of the trace formula of (T1) at each numbered cut. -/
def Lemma1572Both : Prop :=
  Lemma1572Full Yc hper hpc Rs O ∧
  Clauses1572Closed Yc hper hpc Rs O ∧
  ∀ (x : Cs.X pieceSort) {e : Fin k → ℂ}, CutU (frobRegAlg Rs).unit e →
    regAlgProd (frobRegAlg Rs) e (SPL (GG x)) = e →
    ∀ i j : Cs.X centreSortJ, (∃ a ∈ Dom e i j, ChN e (GG x) a ≠ 0) →
      ∃ f, WordChain Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs O [x] e f ∧
        ∀ K : CutSignedCoords (Kc e), CutPieceTraceBoth Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs K x e f i j Yc.hostDB

include Hg Hz comp kc Dd Lc a₀ in
theorem lemma_15_72_both_atCell : Lemma1572Both Yc hper hpc Rs O := by
  refine ⟨lemma_15_72_full_atCell Yc hper hpc Rs O Hg Hz comp kc Dd Lc a₀,
    clauses1572Closed_cell Yc hper hpc Rs O Hg Hz comp kc Dd Lc a₀, ?_⟩
  intro x e he hle i j ha
  exact cutPieceTraceBoth_cell Yc hper Hg Hz comp kc Dd Lc a₀ hpc Rs O x ⟨he.1.1, he.2.2.1, he.2.1⟩ he.1
    (cut_closedDiagramsScalar Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs O he) hle i j ha

end Cell

open SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Assembly.OuterJoin
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Paper.Section15

set_option maxHeartbeats 4000000 in
/-- **Lemma 15.72 (Step 9: transport)**: at every cell of every support pair of a two-power cyclic presentation of
period `2 ^ s`, `1 < s` (the period at least four), of finite type with conjugation roots, at every place, at the
family of Lemma 15.67(a) with every numbering adjoined, the clauses (i) to (v) (`Lemma1572Both`). -/
theorem lemma_15_72_printed_both :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
      (_ : D.ConjugationRoots)
      (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
      [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
      {pc : CodeFamily.Tup (shoreFamily cell.M) bundleSort → ℂ} (hpc : IsPlace cell.M bundleSort pc)
      {Cs : (jointFamily cell.lxfer (partCFamily cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive
        cell.d.conjMirror hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k) (O : OuterOpening (shoreFamily cell.M)),
      Lemma1572Both cell (two_lt_two_pow hs) hpc Rs O := by
  intro q P Rp D s C hs finite roots pair _ _ S cell pc hpc Cs k Rs O
  obtain ⟨a₀⟩ := Lemma1517Stubs.RNatCell.centreSummand_nonempty cell
  exact lemma_15_72_both_atCell cell (two_lt_two_pow hs) hpc Rs O cell.gradeLetterDataOld cell.centreLetterDataOld
    (jCutCompEvery jCutDataEvery C hs finite roots pair S cell) (cellsJWholeDiag C hs finite roots pair S cell).1
    (cellsJWholeDiag C hs finite roots pair S cell).2.1 (cellsJ_crossLaws C hs finite roots pair S cell) a₀

set_option maxHeartbeats 2400000 in
/-- Lemma 15.72 for every cyclic presentation of finite type in the range of Part D.
At every cell, place, numbering and opening, the clauses (i) to (v) (`Lemma1572Both`), (v) with (T1) of
Lemma 15.74, (T2) of Lemma 15.75 and (T3) of Lemma 15.76. -/
theorem lemma_15_72_both_all_presentations {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P}
    {D : FramedProductData P Rp} {s : ℕ} (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s)
    (finite : C.HasFiniteRawType) :
    ∃ (P' : Presentation (q ^ 1) (q ^ 1)) (R' : ResiduePalette P') (D' : FramedProductData P' R')
      (C' : FramedCyclicPresentation D' (2 ^ s)) (finite' : C'.HasFiniteRawType) (_ : D'.ConjugationRoots),
      RootsPresentationOf D C D' C' ∧
      ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D' (2 ^ s))),
        haveI : Nonempty pair.rightSupport := pair.right.rightSupport_nonempty.to_subtype
        haveI : Nonempty pair.leftSupport := pair.left.swapShores.rightSupport_nonempty.to_subtype
        ∀ (S : ChargedSupportInputs D' (2 ^ s) pair) (cell : RNatCell S C' finite')
          {pc : CodeFamily.Tup (shoreFamily cell.M) bundleSort → ℂ} (hpc : IsPlace cell.M bundleSort pc)
          {Cs : (jointFamily cell.lxfer (partCFamily cell.M cell.xfer cell.roots cell.conj cell.keep
            cell.positive cell.d.conjMirror hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k)
          (O : OuterOpening (shoreFamily cell.M)),
          Lemma1572Both cell (two_lt_two_pow hs) hpc Rs O := by
  obtain ⟨P', R', D', C', roots, hf, hrep⟩ := exists_rootsPresentation C finite
  refine ⟨P', R', D', C', hf, roots, hrep, ?_⟩
  intro pair
  have : Nonempty pair.rightSupport := pair.right.rightSupport_nonempty.to_subtype
  have : Nonempty pair.leftSupport := pair.left.swapShores.rightSupport_nonempty.to_subtype
  intro S cell pc hpc Cs k Rs O
  exact lemma_15_72_printed_both C' hs hf roots pair S cell hpc Rs O


end SymPlGH.Paper.Section15Steps


