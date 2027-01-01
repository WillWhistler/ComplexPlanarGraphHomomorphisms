module

public import SymPlGH.Paper.Section15PiecesT3_1572PrintedFinal
public import SymPlGH.Paper.Section15Lemma1576PrintedDefs
public import SymPlGH.Paper.Section15StarReadingsAtCell
public import SymPlGH.Paper.Section15Lemma1576ArcVector

/-!
# Lemma 15.76 ((T3) insertion) as printed, at a cell

* `insertionAtCellPrinted_of_data`: **Lemma 15.76 as printed** (`InsertionAtCellPrinted`) at a cell with its letter,
  sort and diagram data, at every place, numbering and opening.

Paper: Lemma 15.76.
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
  (hper : 2 < period)
  (Hg : CellLetterData Yc Yc.gradeWordCode Yc.gradeLetterPasses)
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




set_option maxHeartbeats 4000000 in
/-- **Lemma 15.76 ((T3) insertion) as printed** at a cell with its data: the scalar `ϰ > 0` of the arcs (the scalar
law), the matrix `φφ^*` of `E_arc` at `ẽ` in a reading keeping adjoints, the insertion `ins(X) = ϰ Y` of a realisable
projection on the string `T₁ T₂`, the passage of the arcs, and the matrix of the insertion, the arcs being cut by `ẽ`
there (`arc_ẽ = (L_ẽ ⊗ 1) arc`, whose insertion into an operator of `eT₁T₂` is that of `arc`). -/
theorem insertionAtCellPrinted_of_data (Lc : CrossLaws (cellCodes Yc (Yc.sortsLeftD hper (Yc.cellSorts Hg Hz comp) kc Dd)))
    (a₀ : Fin (centreCutBlocks (FineCut.centreCutCopiesAt Yc.jFineCut)).r)
    {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ} (hpc : IsPlace Yc.M bundleSort pc)
    {Cs : (jointFamily Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc)).Coords}
    {k : ℕ} (Rs : Cs.FrameResolution k) (O : OuterOpening (shoreFamily Yc.M)) :
    InsertionAtCellPrinted Yc hper hpc Rs O := by
  intro Lw k₀ hk₀ hL Lw₁ LwI Lw₂ hsplit ws₁ ws₂ wsI ws ws' e he et hreach Sc hSc arc ha hΘ hcut harc0
  have hr := hL
  rw [hsplit, List.map_append] at hr
  obtain ⟨hL₁, h2⟩ := CutAlgebra.stringRuns_append_split _ _ k₀ _ _ hr
  rw [List.map_append] at h2
  have hLI := (CutAlgebra.stringRuns_append_split _ _ _ _ _ h2).1
  have hk₁ := stringRuns_end_minimal _ _ k₀ _ hk₀ hL₁
  have hset := t2Setting_of_reach Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs O
    (leftRightAt_cell Yc hper Hg Hz comp kc Dd Lc a₀ hpc Rs O) (rightLeftAt_cell Yc hper Hg Hz comp kc Dd Lc a₀ hpc Rs O)
    ⟨_, hostDB_ne_zero_cell Yc, fun x => ⟨ptrR_pieceProj_cell Yc hper Hg Hz comp kc Dd Lc a₀ hpc Rs x,
      ptrL_pieceProj_cell Yc hper Hg Hz comp kc Dd Lc a₀ hpc Rs x⟩⟩
    (pieceChartOnto_cell Yc hper Hg Hz comp kc Dd hpc Lc a₀ Rs O) Lw₁ hk₀ hL₁ he hreach
  have het := hset.2.2.2.2.2.2.2.1
  have heqe := hset.2.2.2.2.2.2.2.2.1
  obtain ⟨e', ⟨hcut', hrun', hne'⟩, -⟩ := (lemma_15_74_printed_of_leftright Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep
    Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs O
    (leftRightAt_cell Yc hper Hg Hz comp kc Dd Lc a₀ hpc Rs O) (rightLeftAt_cell Yc hper Hg Hz comp kc Dd Lc a₀ hpc Rs O)
    (hostDB_ne_zero_cell Yc) (ptrR_pieceProj_cell Yc hper Hg Hz comp kc Dd Lc a₀ hpc Rs) LwI hk₁ hLI).1 et het
  have hsetI : T2Setting Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs O LwI _ et e' :=
    ⟨leftRightAt_cell Yc hper Hg Hz comp kc Dd Lc a₀ hpc Rs O, rightLeftAt_cell Yc hper Hg Hz comp kc Dd Lc a₀ hpc Rs O,
      ⟨_, hostDB_ne_zero_cell Yc, fun x => ⟨ptrR_pieceProj_cell Yc hper Hg Hz comp kc Dd Lc a₀ hpc Rs x,
        ptrL_pieceProj_cell Yc hper Hg Hz comp kc Dd Lc a₀ hpc Rs x⟩⟩,
      pieceChartOnto_cell Yc hper Hg Hz comp kc Dd hpc Lc a₀ Rs O, hk₁, hLI, het, hcut', hrun', hne'⟩
  obtain ⟨ϰ, hϰpos, haa⟩ := arcSystemM_scalar Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
    hpc hper Rs hSc ha hk₁ hcut harc0
  have hϰ : ϰ ≠ 0 := hϰpos.ne'
  have hSC : ∀ w, Sc w → InNumberedC Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
      (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) Rs O w := fun w hw =>
    realisableCentralProj_inNumberedC Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper
      Rs O (hSc w hw)
  have hce : IsNumCentralProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e :=
    ⟨he.1.1, he.2.2.1, he.2.1⟩
  have hcet : IsNumCentralProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs et :=
    ⟨het.1.1, het.2.2.1, het.2.1⟩
  have hLet0 : leftMulR (frobRegAlg Rs) et ≠ 0 := by
    intro h0
    apply het.2.2.2.2.1
    rw [← eq_leftMulR_mulVec_unit (frobRegAlg_mul_unit Rs) et, h0, Matrix.zero_mulVec]
  have htrc : (leftMulR (frobRegAlg Rs) et).trace ≠ 0 := by
    intro h0
    apply hLet0
    have hh : (leftMulR (frobRegAlg Rs) et)ᴴ = leftMulR (frobRegAlg Rs) et := by
      rw [frobRegAlg_leftMulR_adj, het.2.1]
    have hi : leftMulR (frobRegAlg Rs) et * leftMulR (frobRegAlg Rs) et = leftMulR (frobRegAlg Rs) et := by
      rw [← leftMulR_regAlgProd (frobRegAlg Rs) (frobRegAlg_assoc Rs), het.2.2.1]
    apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    rw [hh, hi, h0]
  refine ⟨ϰ, hϰpos, haa, fun ω τ _ _ => ?_, fun X hXr hXi hXk hXl hXrt => ?_,
    arcSystemM_printed_liftPass Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs O hSC ha, ?_⟩
  · -- the matrix `φφ^*` of `E_arc` at `ẽ`
    exact arcVector_rankOne Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs O hSc ha
      hΘ hϰ haa hcut hcet het.1 het.2.2.2.1 htrc (ω.carried τ)
      (starReadingsAtCell_of_data Yc hper Hg Hz comp kc Dd Lc a₀ hpc Rs O LwI _ et e' hsetI (ω.carried τ))
  · -- `ins(X) = ϰ Y`
    exact insertion_proj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs hSc ha hϰ
      haa hcut ws₁ ws₂ hk₁.1.1 hk₁.1.2.1
      (pieceString_cut_of_runs Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs Lw₁
        hk₀.1.1 hL₁) hXr hXi hXk hXl hXrt
  · -- the clauses of `InsertionAtCell`, through the arcs cut by `ẽ`
    have hLa := arc_leftLin Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs hSc ha
    set Let0 := leftMulR (frobRegAlg Rs) et ⊗ₖ (1 : Matrix ((DWn) 0) ((DWn) 0) ℂ) with hLet0def
    have hSc' : ∀ w, (Sc w ∨ w = et) → InNumberedC Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
        Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) Rs O w := by
      rintro w (hw | rfl)
      · exact hSC w hw
      · exact het.1
    have haE : ArcSystemM (Rs.carrierPass (doubledCarrier Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
        Yc.lxfer hpc)) (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs)
        (fun w => Sc w ∨ w = et) (frobRegAlg Rs) wsI
        ((leftMulR (frobRegAlg Rs) et ⊗ₖ (1 : Matrix ((DWn) wsI.length) ((DWn) wsI.length) ℂ)) * arc) :=
      ArcSystemM.cut (Or.inr rfl) (arcSystemM_mono (fun z hz => Or.inl hz) ha)
    have hE : (leftMulR (frobRegAlg Rs) et ⊗ₖ (1 : Matrix ((DWn) wsI.length) ((DWn) wsI.length) ℂ)) * arc = arc * Let0 :=
      hLa et
    have hΘE : Ps wsI * ((leftMulR (frobRegAlg Rs) et ⊗ₖ (1 : Matrix ((DWn) wsI.length) ((DWn) wsI.length) ℂ)) * arc) =
        (leftMulR (frobRegAlg Rs) et ⊗ₖ (1 : Matrix ((DWn) wsI.length) ((DWn) wsI.length) ℂ)) * arc := by
      rw [hE, ← Matrix.mul_assoc, hΘ]
    have hLh : Let0ᴴ = Let0 := by
      rw [hLet0def, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, frobRegAlg_leftMulR_adj, het.2.1]
    have hLk : Let0 * (leftMulR (frobRegAlg Rs) (CutAlgebra.stringEnd k₀ (Lw₁.map fun p => (pieceProj Yc.M Yc.xfer Yc.roots
        Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs p.1, p.2))) ⊗ₖ (1 : Matrix ((DWn) 0) ((DWn) 0) ℂ)) *
        Let0 = Let0 := by
      rw [hLet0def, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul,
        ← leftMulR_regAlgProd (frobRegAlg Rs) (frobRegAlg_assoc Rs), het.2.2.2.1,
        ← leftMulR_regAlgProd (frobRegAlg Rs) (frobRegAlg_assoc Rs), het.2.2.1]
    have haaE : ((leftMulR (frobRegAlg Rs) et ⊗ₖ (1 : Matrix ((DWn) wsI.length) ((DWn) wsI.length) ℂ)) * arc)ᴴ *
        ((leftMulR (frobRegAlg Rs) et ⊗ₖ (1 : Matrix ((DWn) wsI.length) ((DWn) wsI.length) ℂ)) * arc) =
        (ϰ : ℂ) • Let0 := by
      rw [hE, Matrix.conjTranspose_mul, hLh, Matrix.mul_assoc, ← Matrix.mul_assoc arcᴴ, haa, Matrix.smul_mul,
        Matrix.mul_smul, ← Matrix.mul_assoc, hLk]
    have harc0E : (leftMulR (frobRegAlg Rs) et ⊗ₖ (1 : Matrix ((DWn) wsI.length) ((DWn) wsI.length) ℂ)) * arc ≠ 0 := by
      intro h0
      rw [h0, Matrix.conjTranspose_zero, Matrix.zero_mul] at haaE
      have hL0 : Let0 = 0 := by
        have := haaE.symm
        rwa [smul_eq_zero, or_iff_right (Complex.ofReal_ne_zero.mpr hϰ)] at this
      apply hLet0
      rw [hLet0def] at hL0
      ext i j
      have := congrFun (congrFun hL0 (i, ())) (j, ())
      simpa [Matrix.kroneckerMap_apply] using this
    obtain ⟨-, x', hx', H⟩ := lemma_15_76_printed_cells Yc hper Hg Hz comp kc Dd Lc a₀ hpc Rs O Lw hk₀ hL Lw₁ LwI Lw₂ hsplit
      he hreach hSc' haE hΘE harc0E haaE
    refine ⟨x', hx', fun X hXr hXi hXl hXrt => ?_⟩
    obtain ⟨hex, hall⟩ := H X hXr hXi hXl hXrt
    refine ⟨hex, fun h hh hch => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hall h hh hch
    refine ⟨?_, h2, h3⟩
    rw [← insM_cut_eq Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs ws₁ wsI ws₂ arc hLa
      hce hcet heqe X hXl]
    exact h1

end SymPlGH.Paper.Section15Steps
