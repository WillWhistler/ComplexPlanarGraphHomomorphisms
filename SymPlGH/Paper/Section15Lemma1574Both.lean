module

public import SymPlGH.Paper.Section15Lemma1574Pass
public import SymPlGH.Paper.Section15Lemma1574Point
public import SymPlGH.Paper.Section15Lemma1574Comm
public import SymPlGH.Paper.Section15Lemma1574Scalar
public import SymPlGH.Paper.Section15PiecesChartCloseCounts
public import SymPlGH.Paper.Section15Lemma1575ReadingTrace
public import SymPlGH.Paper.Section15PiecesChartSignedClosureGram

/-! Closing an operator passed by the lifts from the left, over the doubled wire. -/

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
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "V₀" => doubledCarrier M xfer roots conj keep positive d lxfer hpc

local notation "DW" => strType q [false, true]

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "CP" => R.carrierPass V₀

set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "PP" => pieceProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ch" => pieceChartN M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LA" => leftMulR (frobRegAlg R)

set_option quotPrecheck false in
set_option hygiene false in
local notation "NC" => InNumberedC M xfer roots conj keep positive d lxfer Wc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "CT" => IsNumberedCutUnder M xfer roots conj keep positive d lxfer Wc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "CPj" => IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LE" => leftEndProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "RE" => rightEndProj M xfer roots conj keep positive d lxfer hpc R

/-- At adjacent cuts the closures of a point are multiples of the endpoint projections,
with the same coefficient. -/
theorem pieceChartN_closures (O : OuterOpening (shoreFamily M)) (x : Cs.X pieceSort)
    {e f : Fin k → ℂ} (hc : CPj e) (hC : NC O e) (hf : CPj f)
    (hdiag : ClosedDiagramsScalarOn M xfer roots conj keep positive d lxfer hpc R f)
    (hrel : leftCut M xfer roots conj keep positive d lxfer hpc R e (PP x) = rightCut M xfer roots conj keep positive d lxfer hpc R f (PP x))
    (htr : (LA e).trace = (LA f).trace) (hne : (LA e).trace ≠ 0)
    (K : CutSignedCoords (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e))
    (a : Fin k × (Z₀).L → ℂ) (hpt : IsCalcPoint M xfer roots conj keep positive d lxfer hpc hper R e a) :
    ∃ c : ℂ, Codes.ptrR (Ch e (PP x) a) = c • LA e ∧
      Codes.ptrL (CP * Ch e (PP x) a * (CP)ᴴ) = c • LA f := by
  obtain ⟨hc1, hp⟩ := (inNumberedC_iff M xfer roots conj keep positive d lxfer Wc R O e).mp hC
  have h := ((agree_iff_passNatural R (bundleJointCarrier lxfer Wc (Z₀)) e hc1).mpr (hp (Z₀))).symm
  obtain ⟨c, hR⟩ := ptrR_pieceChartN_calcPoint_scalar M xfer roots conj keep positive d lxfer hpc hper R hc h K x a hpt
  refine ⟨c, hR, ptrL_carried_pieceChartN_scalar M xfer roots conj keep positive d lxfer hpc R x hc hf hdiag hrel htr hne a hR ?_ ?_ ?_⟩
  · exact ptrL_carried_comm_leftMulR M xfer roots conj keep positive d lxfer hpc R _ fun z =>
      (pieceChartN_calcPoint_comm_numLeft M xfer roots conj keep positive d lxfer hpc hper R hc.1 x a hpt z).symm
  · exact ptrL_carried_comm_rightMulR M xfer roots conj keep positive d lxfer hpc R _
      (pieceChartN_rightLinear M xfer roots conj keep positive d lxfer hpc R e (pieceProj_numRight_comm M xfer roots conj keep positive d lxfer hpc R x) a)
  · exact fun B _ => ptrL_carried_pass M xfer roots conj keep positive d lxfer hpc R _ B (pieceChartN_calcPoint_liftPasses M xfer roots conj keep positive d lxfer hpc hper R O hC x a hpt B)

end SymPlGH.Paper.Section15Steps

