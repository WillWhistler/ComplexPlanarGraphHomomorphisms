module

public import SymPlGH.Paper.Section15PiecesChartCountsPlaces
public import SymPlGH.Paper.Section15PiecesChartSummandSamePlace
public import SymPlGH.Paper.Section15Lemma1572SignedReadingCell
public import SymPlGH.Paper.Section15PiecesLiftLetterClosures
public import SymPlGH.Paper.Section15CutsActionsAlike
public import SymPlGH.Paper.Section15PiecesChartSummandPlaceBalance

/-!
# Lemma 15.72 at the cells: the chart of a cut piece from its inputs

At a cell of the odd route, at the family of Lemma 15.67(a) with one numbering adjoined, over `ℂ`, `d` the residual
dimension of the cell.

* `cutLiftCalc_closedScalars_of_diag`, `cutSignedCoords_printed_of_diag`: at a cut `e` of the calculus of the lifts on
  which the closed diagrams of the lifts are scalars (as in Lemma 15.71), the closed diagrams of the calculus of the
  lifts at `e` are scalars, and the calculus has signed coordinates;
* `chart_active_e_ne_zero`, `leftCut_e_ne_zero`, `chartPairBalanced_cell_of_place`: a cut with an active pair or a
  nonzero cut piece is not zero; the cut pair of two summands at one place lies in the balanced part;
* `chartDomain_finrank_cell_of_signedInputs`: the dimension `d² tr L_e` of the domain `𝖠` at an active pair, from the
  signed inputs of the pair (`CutSignedPairInputs`) and the two summands at one place;
* `chartGram_scalar_cell_of_signedPairs`, `pieceChart_counts_cell_of_signedPairs`,
  `pieceChart_active_cell_of_signedPairs`: the Gram scalar on `𝖠`, the chart of a cut piece and an active pair, from the
  signed reading of the domain at the active pairs (`ChartPairSigned`) and the two summands at one place.

Paper: Lemma 15.71 (Step 8, (15.chartgram)); Lemma 15.72(i), (ii), (v); Lemma 15.75; (15.bundlesum).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps.SignedCoordsAt

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Paper.Section15Steps.NumberedCalculus
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Lf" => wordLeft M xfer roots conj keep positive d lxfer hpc R

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "CL" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R

/-- **The closed diagrams of the lifts are scalars on a cut as in Lemma 15.71** (the proof of Lemma 15.72, *the
calculus of the lifts*): at a cut `e` of the calculus of the lifts on which the closed diagrams of the lifts are
scalars, every map of the calculus of the lifts at `e` from the empty word to itself is a multiple of `L_e ⊗ 1`. -/
theorem cutLiftCalc_closedScalars_of_diag (E : LiftCut M xfer roots conj keep positive d lxfer hpc R)
    (hdiag : ClosedDiagramsScalarOn M xfer roots conj keep positive d lxfer hpc R E.e) :
    ∀ h ∈ (CL E.e).maps [] [], ∃ c : ℂ, h = c • Lf [] E.e := by
  intro h hh
  induction hh using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, hg, rfl⟩ := hx
    set T := closedOp M xfer roots conj keep positive d hpc g
    have hTL : ∀ a, T * leftMulR (frobRegAlg R) a = leftMulR (frobRegAlg R) a * T := fun a =>
      closedOp_comm M xfer roots conj keep positive d hpc (hg.2.1 a)
    have hTR : ∀ a, T * rightMulR (frobRegAlg R) a = rightMulR (frobRegAlg R) a * T := fun a => by
      have h2 := hg.2.2.1 a
      rw [wordRight_nil_eq] at h2
      exact closedOp_comm M xfer roots conj keep positive d hpc h2
    obtain ⟨c, hc⟩ := hdiag T hTL hTR
      fun B _ => closedLift_passNatural M xfer roots conj keep positive d lxfer hpc hper R hg B
    refine ⟨c, ?_⟩
    have hL := leftMulR_mul_eq_smul M xfer roots conj keep positive d lxfer hpc R E.central.1 T hTL hc
    unfold wordLeft
    rw [eq_closedOp_kron M xfer roots conj keep positive d hpc g, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hL,
      Matrix.smul_kronecker]
  | zero => exact ⟨0, by rw [zero_smul]⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, rfl⟩ := hx
    obtain ⟨c', rfl⟩ := hy
    exact ⟨c + c', by rw [add_smul]⟩
  | smul a x _ hx =>
    obtain ⟨c, rfl⟩ := hx
    exact ⟨a * c, by rw [smul_smul]⟩

/-- **Signed coordinates of the calculus of the lifts at a cut as in Lemma 15.71** (the proof of Lemma 15.72, *the
calculus of the lifts*; Theorem 13.32(a)): at a cut `e ≠ 0` of the calculus of the lifts on which the closed diagrams
of the lifts are scalars, the calculus of the lifts at `e` has signed coordinates. -/
noncomputable def cutSignedCoords_printed_of_diag (E : LiftCut M xfer roots conj keep positive d lxfer hpc R)
    (hdiag : ClosedDiagramsScalarOn M xfer roots conj keep positive d lxfer hpc R E.e) (hne : E.e ≠ 0) :
    CutSignedCoords (CL E.e) :=
  (genIsometries M xfer roots conj keep positive d lxfer hpc hper R E).transferCoordsL
    (wordLiftDuals (liftDuals_genBundle M xfer roots conj keep positive d lxfer hpc hper R E))
    (exists_unitarySuperFibre_genBundle M xfer roots conj keep positive d lxfer hpc hper R E
      (liftDuals_genBundle M xfer roots conj keep positive d lxfer hpc hper R E) hne
      (cutLiftCalc_closedScalars_of_diag M xfer roots conj keep positive d lxfer hpc hper R E hdiag)).choose
    (wordLiftCalc_closedScalars M xfer roots conj keep positive d lxfer hpc hper R E
      (genBundle M xfer roots conj keep positive d hpc)
      (cutLiftCalc_closedScalars_of_diag M xfer roots conj keep positive d lxfer hpc hper R E hdiag))
    (wordLiftCalc_e_ne M xfer roots conj keep positive d lxfer hpc hper R E
      (genBundle M xfer roots conj keep positive d hpc) hne)
    (letterClosures_genBundle M xfer roots conj keep positive d lxfer hpc hper R E)

end SymPlGH.Paper.Section15Steps.SignedCoordsAt

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Paper.Section15 SymPlGH.Evaluation.Odd.Record.RNatCell SymPlGH.Algebra.SuperStar
  SymPlGH.Evaluation.Odd.Codes
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q₀ : ℕ} {P : Presentation q₀ q₀} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S₀ : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Yc : RNatCell S₀ C finite)

set_option quotPrecheck false in
set_option hygiene false in
local notation "HA" => (zeroAlgCode Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc).H

set_option quotPrecheck false in
set_option hygiene false in
local notation "BA" => gradeZeroAlgBundle Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "WU" => ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ
  zeroAlgU Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Th" => zeroAlgTheta Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "Spl" => zeroAlgPairSplit Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Dom" => chartDomain Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "ChN" => pieceChartN Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "GG" => pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "AtPl" => CutSummandAtPlace Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
  hpc Rs O

set_option quotPrecheck false in
set_option hygiene false in
local notation "Kc" => cutLiftCalc Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "Sig" => ChartPairSigned Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc
  hper Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "Inp" => CutSignedPairInputs Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
  hpc hper Rs

/-- A central projection of `𝒩` on which the chart of a piece does not vanish at a pair of numbered summands is not
zero. -/
theorem chart_active_e_ne_zero {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ} (hpc : IsPlace Yc.M bundleSort pc)
    {Cs : (jointFamily Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
      hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k) (x : Cs.X pieceSort) {e : Fin k → ℂ} (i j : Cs.X centreSortJ)
    (ha : ∃ a ∈ Dom e i j, ChN e (GG x) a ≠ 0) : e ≠ 0 := by
  rintro rfl
  obtain ⟨a, haD, hne⟩ := ha
  apply hne
  have h0 : chartDomainProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs 0 i j =
      0 := by
    have hL : leftMulR (frobRegAlg Rs) (0 : Fin k → ℂ) = 0 := by
      ext i b
      simp [leftMulR]
    unfold chartDomainProj zeroAlgPairCut
    rw [hL, Matrix.zero_kronecker, Matrix.zero_mul, Matrix.zero_kronecker, Matrix.zero_mul]
    ext a b
    simp
  unfold chartDomain at haD
  rw [h0] at haD
  obtain ⟨v, rfl⟩ := haD
  simp

/-- A central projection of `𝒩` that does not annihilate a piece from the left is not zero. -/
theorem leftCut_e_ne_zero {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ} (hpc : IsPlace Yc.M bundleSort pc)
    {Cs : (jointFamily Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
      hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k) {e : Fin k → ℂ}
    {G : Matrix (Fin k × strType q₀ [false, true]) (Fin k × strType q₀ [false, true]) ℂ}
    (hne : leftCut Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e G ≠ 0) :
    e ≠ 0 := by
  rintro rfl
  apply hne
  unfold leftCut
  rw [numLeft_zero Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs, Matrix.zero_mul]

/-- **The cut pair of two summands at one place lies in the balanced part, at a cell** (Lemma 15.72, Step 8): from
the product over `𝒩` of two lifts at one place lying in the part where the labels are equal. -/
theorem chartPairBalanced_cell_of_place (hper : 2 < period)
    {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ} (hpc : IsPlace Yc.M bundleSort pc)
    {Cs : (jointFamily Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
      hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k) (O : OuterOpening (shoreFamily Yc.M)) {e : Fin k → ℂ}
    (hc : IsNumCentralProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e)
    (hC : InNumberedC Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
      (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) Rs O e)
    (hsame : ∀ l r : Fin (O.n + 2), O.sort l = false → O.sort r = true →
      WU * (WU)ᴴ * (HMul.hMul (afterBundle Rs (BA) (Th O l r)) (Th O l r ⊗ₖ (1 : Matrix HA HA ℂ))).submatrix Spl Spl =
        (HMul.hMul (afterBundle Rs (BA) (Th O l r)) (Th O l r ⊗ₖ (1 : Matrix HA HA ℂ))).submatrix Spl Spl) :
    ∀ (i j : Cs.X centreSortJ) (l r : Fin (O.n + 2)), O.sort l = false → O.sort r = true →
      AtPl e i l r → AtPl e j l r →
      ChartPairBalanced Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e i j :=
  fun i j l r hl hr hi hj => zeroAlgPairCut_contained_of_place Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive
    Yc.d.conjMirror Yc.lxfer hpc Rs hc
    (zeroAlgPass_leftMulR_of_inNumberedC Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
      hpc Rs hc hC) hsame i j l r hl hr hi hj

section Printed

variable (hper : 2 < period) {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ} (hpc : IsPlace Yc.M bundleSort pc)
  {Cs : (jointFamily Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
    hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k) (O : OuterOpening (shoreFamily Yc.M))

include hper in
/-- **The dimension of the domain of the chart at a cell, from the signed inputs** (Lemma 15.71, Step 8): at a cut
`e ≤ sp′` as in Lemma 15.71 and numbered summands `i`, `j` on which the chart does not vanish, the domain `𝖠` has the
dimension `d² tr L_e`, `d` the residual dimension, given the signed inputs of the pair
`(i, j)` in every signed coordinates at `e` and the two summands of every active pair at one place. -/
theorem chartDomain_finrank_cell_of_signedInputs (x : Cs.X pieceSort) {e : Fin k → ℂ} (hc : IsNumCentralProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e)
    (hC : InNumberedC Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
      (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) Rs O e)
    (hdiag : ClosedDiagramsScalarOn Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e)
    (hle : regAlgProd (frobRegAlg Rs) e (leftEndProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x)) = e)
    (i j : Cs.X centreSortJ) (ha : ∃ a ∈ chartDomain Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e i j, pieceChartN Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x) a ≠ 0)
        (hpt : ∀ i j : Cs.X centreSortJ, (∃ a ∈ Dom e i j, ChN e (GG x) a ≠ 0) →
      ∃ l r : Fin (O.n + 2), O.sort l = false ∧ O.sort r = true ∧ AtPl e i l r ∧ AtPl e j l r)
    (hin : ∀ K : CutSignedCoords (Kc e), Inp K x i j Yc.hostDB) :
    (Module.finrank ℂ (chartDomain Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e i j) : ℂ) = (Yc.hostDB : ℂ) ^ 2 * Matrix.trace (leftMulR (frobRegAlg Rs) e) := by
  let ω : CutSignedCoords (Kc e) := SignedCoordsAt.cutSignedCoords_printed_of_diag Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
    Yc.lxfer hpc hper Rs ⟨e, hc, wordRight_eq_wordLeft_of_inNumberedC Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs hC⟩ hdiag (chart_active_e_ne_zero Yc hpc Rs x i j ha)
  obtain ⟨hi, -⟩ := chartDomainProj_proj_cell_of_places Yc hper hpc Rs O x hc hC hdiag hle i j ha ω hpt
    (chartPairBalanced_cell_of_place Yc hper hpc Rs O hc hC (zeroAlgTheta_same_place Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs O))
  have I := hin ω
  obtain ⟨-, hNi⟩ := summandAlg_gradedSimple I.F.fibreAlgebra_special (hostDB_pos Yc) I.hd I.hpi I.hppi I.hpsi I.hτi
  obtain ⟨-, hNj⟩ := summandAlg_gradedSimple I.F.fibreAlgebra_special (hostDB_pos Yc) I.hd I.hpj I.hppj I.hpsj I.hτj
  have hJ1 := I.F.signedImageJ_iso I.hpi I.hppi I.hpsi I.hpj I.hppj I.hpsj I.Uh I.hPi I.hPj I.hri I.hrj I.hU I.hUH I.hbal
  have hJ2 := I.F.signedImageJ_range I.hpi I.hppi I.hpsi I.hpj I.hppj I.hpsj I.Uh I.hPi I.hPj I.hri I.hrj
  refine chartDomain_dim_of_signed Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper
    Rs (e := e) i j ω hi
    (chartDomainProj_mem_cutLiftCalc Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc
      hper Rs e i j)
    (I.F.signedImageJ I.hpi I.hppi I.hpsi I.hpj I.hppj I.hpsj I.Uh * I.Sw) ?_ ?_ ?_
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc I.Sw, I.hSwH, Matrix.one_mul, hJ2]
    exact I.hrange
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ I.Sw, hJ1, Matrix.one_mul, I.hSw]
  · rw [Fintype.card_fin, gTensorAlg_N, hNi, hNj]
    push_cast
    ring

include hper in
/-- **The Gram of the chart is a scalar on its domain at a cell, from the signed reading** (Lemma 15.71,
(15.chartgram)): given, in every signed coordinates at `e`, the signed reading of the
domain at the pair `(i, j)` (`ChartPairSigned`), and the two summands of every active pair at one place. -/
theorem chartGram_scalar_cell_of_signedPairs (x : Cs.X pieceSort) {e : Fin k → ℂ} (hc : IsNumCentralProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e)
    (hC : InNumberedC Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
      (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) Rs O e)
    (hdiag : ClosedDiagramsScalarOn Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e)
    (hle : regAlgProd (frobRegAlg Rs) e (leftEndProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x)) = e)
    (i j : Cs.X centreSortJ) (ha : ∃ a ∈ chartDomain Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e i j, pieceChartN Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x) a ≠ 0)
        (hpt : ∀ i j : Cs.X centreSortJ, (∃ a ∈ Dom e i j, ChN e (GG x) a ≠ 0) →
      ∃ l r : Fin (O.n + 2), O.sort l = false ∧ O.sort r = true ∧ AtPl e i l r ∧ AtPl e j l r)
    (hsig : ∀ K : CutSignedCoords (Kc e), Sig x e K i j (Yc.hostDB : ℂ)) :
    ∃ c : ℂ, ∀ a ∈ chartDomain Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e i j,
      star a ⬝ᵥ pieceChartGram₀ Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x *ᵥ a = c * (star a ⬝ᵥ a) := by
  let ω : CutSignedCoords (Kc e) := SignedCoordsAt.cutSignedCoords_printed_of_diag Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
    Yc.lxfer hpc hper Rs ⟨e, hc, wordRight_eq_wordLeft_of_inNumberedC Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs hC⟩ hdiag (chart_active_e_ne_zero Yc hpc Rs x i j ha)
  obtain ⟨B, B', J, hB, hB', hj, hiso, hp, hl', hr', -⟩ := hsig ω
  exact chartGram_scalar_cell_of_places Yc hper hpc Rs O x hc hC hdiag hle i j ha ω hpt
    (chartPairBalanced_cell_of_place Yc hper hpc Rs O hc hC (zeroAlgTheta_same_place Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs O)) hB hB' J hj hiso hp hl' hr'

end Printed

/-- **The chart of a cut piece at a cell, from the signed reading at the active pairs** (Lemma 15.71, Step 8): at
every central projection `e ≤ sp′` with `eG ≠ 0`, an injective chart into the algebra of the cut piece from a domain
of dimension `d² tr L_e`, given the signed reading of the domain at every active pair in
every signed coordinates at `e` and the two summands of every active pair at one place. -/
theorem pieceChart_counts_cell_of_signedPairs (hper : 2 < period)
    {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ} (hpc : IsPlace Yc.M bundleSort pc)
    {Cs : (jointFamily Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
      hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k) (O : OuterOpening (shoreFamily Yc.M)) (x : Cs.X pieceSort) (e : Fin k → ℂ)
    (he : IsNumCentralProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e)
    (hC : InNumberedC Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc)
        Rs O e)
    (hdiag : (∀ T : Matrix (Fin k) (Fin k) ℂ, (∀ a, T * leftMulR (frobRegAlg Rs) a = leftMulR (frobRegAlg Rs) a * T) →
        (∀ a, T * rightMulR (frobRegAlg Rs) a = rightMulR (frobRegAlg Rs) a * T) →
        (∀ B : BundleData (M := Yc.M) (xfer := Yc.xfer) (roots := Yc.roots) (conj := Yc.conj) (keep := Yc.keep)
          (positive := Yc.positive) (d := Yc.d.conjMirror) hpc, IsTwoLetterPart B.X →
          MatrixPassNatural
            (Rs.carrierPass (bundleJointCarrier Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) B))
            (Rs.carrierPass (bundleJointCarrier Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) B)) T) →
        ∃ c : ℂ, regAlgProd (frobRegAlg Rs) e (T *ᵥ (frobRegAlg Rs).unit) = c • e))
    (hle : regAlgProd (frobRegAlg Rs) e (leftEndProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x)) = e)
    (hne : leftCut Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x) ≠ 0)
        (hpt : ∀ i j : Cs.X centreSortJ, (∃ a ∈ Dom e i j, ChN e (GG x) a ≠ 0) →
      ∃ l r : Fin (O.n + 2), O.sort l = false ∧ O.sort r = true ∧ AtPl e i l r ∧ AtPl e j l r)
    (hsig : ∀ K : CutSignedCoords (Kc e), ∀ i j : Cs.X centreSortJ, (∃ a ∈ Dom e i j, ChN e (GG x) a ≠ 0) →
      Sig x e K i j (Yc.hostDB : ℂ)) :
    ∃ (Dm : Type) (_ : AddCommGroup Dm) (_ : Module ℂ Dm) (_ : FiniteDimensional ℂ Dm)
      (ch : Dm →ₗ[ℂ] Matrix (Fin k × strType q₀ [false, true]) (Fin k × strType q₀ [false, true]) ℂ),
      Function.Injective ch ∧
      (∀ y, leftCut Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x) * ch y = ch y ∧ ch y * leftCut Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x) = ch y ∧
        ∀ z, ch y * numRight Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs z = numRight Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs z * ch y) ∧
      (Module.finrank ℂ Dm : ℂ) = (Yc.hostDB : ℂ) ^ 2 * (leftMulR (frobRegAlg Rs) e).trace :=
  let ω : CutSignedCoords (Kc e) := SignedCoordsAt.cutSignedCoords_printed_of_diag Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep
    Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs ⟨e, he, wordRight_eq_wordLeft_of_inNumberedC Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs hC⟩ hdiag (leftCut_e_ne_zero Yc hpc Rs hne)
  pieceChart_counts_of_signed Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs x
    he hC hne ω
    (fun i j ha => by
      obtain ⟨l, r, hl, hr, hi, hj'⟩ := hpt i j ha
      exact chartPairBalanced_cell_of_place Yc hper hpc Rs O he hC
        (zeroAlgTheta_same_place Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs O) i j l r hl hr hi hj')
    (hsig ω)

/-- **An active pair of numbered summands at a cut piece of a cell, from the signed reading at the active pairs**
(Lemma 15.72, Step 8): for a cut `e` of `𝒞` below the left end projection of a piece with `eG ≠ 0`, numbered
summands `i`, `j` with the chart not vanishing on the domain `𝖠` at `(i, j)`, the dimension `d² tr L_e` of `𝖠` and the
Gram scalar on `𝖠`, given the signed reading of the domain at every active pair in every
signed coordinates at `e` and the two summands of every active pair at one place. -/
theorem pieceChart_active_cell_of_signedPairs (hper : 2 < period)
    {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ} (hpc : IsPlace Yc.M bundleSort pc)
    {Cs : (jointFamily Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
      hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k) (O : OuterOpening (shoreFamily Yc.M)) (x : Cs.X pieceSort)
    (e : Fin k → ℂ)
    (he : IsNumberedCutUnder Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
      (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) Rs O
      (leftEndProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x)) e)
    (hne : leftCut Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x) ≠ 0)
        (hpt : ∀ i j : Cs.X centreSortJ, (∃ a ∈ Dom e i j, ChN e (GG x) a ≠ 0) →
      ∃ l r : Fin (O.n + 2), O.sort l = false ∧ O.sort r = true ∧ AtPl e i l r ∧ AtPl e j l r)
    (hsig : ∀ K : CutSignedCoords (Kc e), ∀ i j : Cs.X centreSortJ, (∃ a ∈ Dom e i j, ChN e (GG x) a ≠ 0) →
      Sig x e K i j (Yc.hostDB : ℂ)) :
    ∃ i j : Cs.X centreSortJ,
      (Module.finrank ℂ (chartDomain Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e i j) : ℂ) =
          (Yc.hostDB : ℂ) ^ 2 * Matrix.trace (leftMulR (frobRegAlg Rs) e) ∧
      (∃ c : ℂ, ∀ a ∈ chartDomain Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e i j,
        star a ⬝ᵥ pieceChartGram₀ Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x *ᵥ a = c * (star a ⬝ᵥ a)) ∧
      ∃ a ∈ chartDomain Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e i j, pieceChartN Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x) a ≠ 0 :=
  let ω : CutSignedCoords (Kc e) := SignedCoordsAt.cutSignedCoords_printed Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep
    Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs ⟨e, ⟨he.1.1, he.2.2.1, he.2.1⟩,
      wordRight_eq_wordLeft_of_inNumberedC Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs he.1⟩ O he he.2.2.2.2.1
  pieceChart_active_of_signed Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs x
    ⟨he.1.1, he.2.2.1, he.2.1⟩ he.1 hne ω
    (fun i j ha => by
      obtain ⟨l, r, hl, hr, hi, hj'⟩ := hpt i j ha
      exact chartPairBalanced_cell_of_place Yc hper hpc Rs O ⟨he.1.1, he.2.2.1, he.2.1⟩ he.1
        (zeroAlgTheta_same_place Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs O) i j l r hl hr hi hj')
    (hsig ω)

end SymPlGH.Paper.Section15Steps
