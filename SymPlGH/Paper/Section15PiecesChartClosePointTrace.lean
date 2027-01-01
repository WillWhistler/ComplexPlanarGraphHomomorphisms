module

public import SymPlGH.Paper.Section15PiecesChartClosePointDefs
public import SymPlGH.Paper.Section15PiecesChartGramFrame
public import SymPlGH.Paper.Section15PiecesChartGramTrace
public import SymPlGH.Paper.Section15PiecesChartStepDefs
public import SymPlGH.Paper.Section15PiecesChartRegularLetterUnit
public import SymPlGH.Paper.Section15PiecesChartPiece1572
public import SymPlGH.Paper.Section15PiecesT2_1572Piece
public import SymPlGH.Paper.Section15Lemma1572ClauseFive
public import SymPlGH.Paper.Section15PiecesPartialTraces1572

/-!
# Physical closure of the one-letter point

The cut Gram factors through the domain projection. Projecting the
coefficient of the unit therefore leaves its physical chart unchanged.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

private theorem close_gram_factor {I K : Type} [Fintype I] [DecidableEq I] [Fintype K]
    (f : (I → ℂ) →ₗ[ℂ] Matrix K K ℂ) (P : Matrix I I ℂ) {c : ℂ}
    (hg : (chartLinMatrix f)ᴴ * chartLinMatrix f = c • P) (hi : P * P = P) (v : I → ℂ) :
    f (P *ᵥ v) = f v := by
  apply sub_eq_zero.mp
  rw [← map_sub, ← Matrix.trace_conjTranspose_mul_self_eq_zero_iff, ← chart_gram_trace,
    hg, Matrix.smul_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hi, sub_self,
    smul_zero, dotProduct_zero]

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "V₀" => doubledCarrier M xfer roots conj keep positive d lxfer hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "Pr" => pieceProj M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "LC" => leftCut M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "LE" => leftEndProj M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "LA" => leftMulR (frobRegAlg R)
set_option quotPrecheck false in
set_option hygiene false in
local notation "Ch" => pieceChartN M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "Pt" => chartClosePoint M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "Bsl" => chartSliceArray (chartSlices M xfer roots conj keep positive d hpc)
set_option quotPrecheck false in
set_option hygiene false in
local notation "DP" => chartDomainProj M xfer roots conj keep positive d lxfer hpc R

variable (O : OuterOpening (shoreFamily M)) (x : Cs.X pieceSort)
  {e : Fin k → ℂ} (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
  (hC : InNumberedC M xfer roots conj keep positive d lxfer Wc R O e)

include hc hC in
set_option maxHeartbeats 1000000 in
/-- The Gram of a cut one-letter chart is the physical closure of the cut. -/
theorem chart_close_point_gram :
    (chartLinMatrix (Ch e (Pr x)))ᴴ * chartLinMatrix (Ch e (Pr x)) =
    chartClosedGram Bsl (LC e (Pr x)) := by
  have hright : RightLin (frobRegAlg R) (doubledPass M xfer roots conj keep positive d lxfer hpc R)
      (doubledPass M xfer roots conj keep positive d lxfer hpc R) (LC e (Pr x)) := by
    intro z
    rw [← numRight_eq_passRightAct M xfer roots conj keep positive d lxfer hpc R z]
    exact leftCut_comm_numRight M xfer roots conj keep positive d lxfer hpc R
      (pieceProj_numRight_comm M xfer roots conj keep positive d lxfer hpc R x) (e := e) z
  have he := (inNumberedC_rightAct_eq_leftAct M xfer roots conj keep positive d lxfer hpc R O hC Z₀).symm
  have hh : (LC e (Pr x))ᴴ = LC e (Pr x) := by
    unfold leftCut
    rw [Matrix.conjTranspose_mul, pieceProj_herm, numLeft_pieceProj_comm]
    unfold numLeft
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, frobRegAlg_leftMulR_adj, hc.2.2]
  exact balancedChart_gram R V₀ (chartAction M xfer roots conj keep positive d hpc) (LC e (Pr x)) hright
    (leftCut_pieceProj_idem M xfer roots conj keep positive d lxfer hpc R hc x)
    hh (leftCut_comm_liftChart_printed M xfer roots conj keep positive d lxfer hpc R he x)

include hc hC in
set_option maxHeartbeats 620000 in
/-- Projecting the unit to the one-letter domain reads as the cut piece. -/
theorem chart_close_point_unit (i j : Cs.X centreSortJ)
    (hP : DP e i j * DP e i j = DP e i j)
    {c : ℂ} (hg : chartClosedGram Bsl (LC e (Pr x)) = c • DP e i j) :
    Ch e (Pr x) (Pt e i j) = LC e (Pr x) := by
  have hgram := (chart_close_point_gram M xfer roots conj keep positive d lxfer hpc R O x hc hC).trans hg
  unfold chartClosePoint
  rw [close_gram_factor _ _ hgram hP]
  exact pieceChartN_unit M xfer roots conj keep positive d lxfer hpc R
    (leftCut_pieceProj_idem M xfer roots conj keep positive d lxfer hpc R hc x) _
    (chart_physical_slices_unit M xfer roots conj keep positive d lxfer hpc
      (chartUnitLift_exists M xfer roots conj keep positive d hpc).choose_spec)

include hc hC in
set_option maxHeartbeats 620000 in
/-- Closing the projected unit gives the scalar of the piece on the left end cut. -/
theorem chart_close_point_trace (hle : regAlgProd (frobRegAlg R) e (LE (Pr x)) = e) {r : ℂ}
    (hR : Codes.ptrR (Pr x) = r • LA (LE (Pr x))) (i j : Cs.X centreSortJ)
    (hP : DP e i j * DP e i j = DP e i j)
    {c : ℂ} (hg : chartClosedGram Bsl (LC e (Pr x)) = c • DP e i j) :
    Codes.ptrR (Ch e (Pr x) (Pt e i j)) = r • LA e := by
  rw [chart_close_point_unit M xfer roots conj keep positive d lxfer hpc R O x hc hC i j hP hg,
    leftCut, numLeft, codes_ptrR_kron_one_mul, hR, Matrix.mul_smul,
    ← leftMulR_regAlgProd _ (frobRegAlg_assoc R), hle]

end SymPlGH.Paper.Section15Steps
