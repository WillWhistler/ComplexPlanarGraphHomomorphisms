module

public import SymPlGH.Paper.Section15PiecesT3_1572PrintedSetting
public import SymPlGH.Paper.Section15PiecesChartDualFromPlaces
public import SymPlGH.Paper.Section15PiecesChartPlaceAgreeFinal
public import SymPlGH.Paper.Section15PiecesChartPlaceAgreeIdeal
public import SymPlGH.Paper.Section15Lemma1572SignedReadingCell
public import SymPlGH.Paper.Section15Lemma1575AssemblyStubs

/-!
# Lemma 15.76 ((T3) insertion) at the cells, as printed: (T2e) in signed coordinates

* `t2eCoords_cell`: (T2e) in signed coordinates at a cell, in the setting of (T2), from the lifted maps `Θ`.

Paper: Lemma 15.75 (T2e); Lemma 15.72, Step 8; Lemma 15.76.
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

set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "zw" => zeroWord Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LO" => LiftObj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "CL" => cutLiftCalc Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "LWP" => liftWordProd Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "vc" => vecCol Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "Lf" => wordLeft Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ch" => pieceStringChart Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ps" => pieceString Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "MU" => mapUnitVec Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "UN" => fun (u : (Z₀).L → ℂ) (n : ℕ) => chartPure (frobRegAlg Rs).unit (stringUnitVec Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc u n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "DWn" => fun (n : ℕ) => strType q₀ (doubledWord n)



/-- **(T2e) in signed coordinates at a cell** (Lemma 15.75 (T2e)), in the setting of (T2) along a string from `k₀`:
the two summands of every active pair lie at one place (Lemma 15.72, Step 8) when the maps `Θ` of the places are maps
of the lifts, and the signed reading of every cut piece follows (the dual pair from the places). -/
theorem t2eCoords_cell (L : CrossLaws (cellCodes Yc (Yc.sortsLeftD hper (Yc.cellSorts Hg Hz comp) kc Dd)))
    (a : Fin (centreCutBlocks (FineCut.centreCutCopiesAt Yc.jFineCut)).r)
    {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ} (hpc : IsPlace Yc.M bundleSort pc)
    {Cs : (jointFamily Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k)
    (O : OuterOpening (shoreFamily Yc.M))
    (hΘ : ∀ l r, O.sort l = false → O.sort r = true →
      IsLiftMap Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs (B := gradeZeroAlgBundle Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) (B' := gradeZeroAlgBundle Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc)
        (zeroAlgTheta Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs O l r)) :
    ∀ (L₁ : List (Cs.X pieceSort × (Fin k → ℂ))) {k₀' e' f' : Fin k → ℂ},
      T2Setting Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs O L₁ k₀' e' f' →
      T2eCoords Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs (L₁.map Prod.fst) k₀'
        (CutAlgebra.stringEnd k₀' (L₁.map fun p => (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs p.1, p.2))) e' f' := by
  intro L₁ k₀' e' f' h
  have hpl : ∀ (x : Cs.X pieceSort) (e : Fin k → ℂ),
      IsNumberedCutUnder Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) Rs O
        (leftEndProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x)) e →
      leftCut Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x) ≠ 0 →
      ∀ i j, (∃ a ∈ chartDomain Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e i j,
          pieceChartN Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x) a ≠ 0) →
        ∃ l r : Fin (O.n + 2), O.sort l = false ∧ O.sort r = true ∧
          CutSummandAtPlace Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs O e i l r ∧ CutSummandAtPlace Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs O e j l r := by
    intro x e he _ i j ha
    have hc : IsNumCentralProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e := ⟨he.1.1, he.2.2.1, he.2.1⟩
    have hagree := wordRight_eq_wordLeft_of_inNumberedC Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs he.1
    let ω : CutSignedCoords (cutLiftCalc Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs e) := SignedCoordsAt.cutSignedCoords_printed
      Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs ⟨e, hc, hagree⟩ O he he.2.2.2.2.1
    exact cutSummand_common_place Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs O hc
      (zeroAlgPass_leftMulR_of_inNumberedC Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs hc he.1) hagree ω hΘ
      (zeroAlgThetaCutIdeal_holds Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs O hc.2.1 hc.1 hagree) Yc.jFineCut (hostDB_pos Yc)
      (hostDB_eq_jFineCut_vacuum Yc) (G := pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x) i j ha
  obtain ⟨hletter, hread⟩ := chart_dual_from_places Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs O (hostDB_pos Yc) Yc.jFineCut
    (hostDB_eq_jFineCut_vacuum Yc) (ptrR_pieceProj_cell Yc hper Hg Hz comp kc Dd L a hpc Rs)
    (ptrL_pieceProj_cell Yc hper Hg Hz comp kc Dd L a hpc Rs) hpl
  exact Lemma1575Stubs.t2eCoords_of_setting Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs O L₁ h hletter (hostDB_pos Yc)
    (ptrR_pieceProj_cell Yc hper Hg Hz comp kc Dd L a hpc Rs) (ptrL_pieceProj_cell Yc hper Hg Hz comp kc Dd L a hpc Rs)
    hread

end SymPlGH.Paper.Section15Steps
