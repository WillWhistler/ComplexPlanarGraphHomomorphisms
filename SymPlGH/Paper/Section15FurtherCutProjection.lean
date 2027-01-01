module

public import SymPlGH.Paper.Section15Lemma1571ClosedSelector

/-! The further cuts by the two numbered centre labels of Lemma 15.69. -/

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

section Family

open SymPlGH.Evaluation.Odd.Codes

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

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "ZW" => centreWithProduct M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "JW" => pairLoopsWithProduct M xfer roots conj keep positive d hpc true

set_option quotPrecheck false in
set_option hygiene false in
local notation "ρ" => pieceAction M xfer roots conj keep positive d lxfer hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "DW" => strType q [false, true]

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "GG" => pieceProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LC" => leftCut M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "NL" => numLeft M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Q₁" => centreLabelFirst M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Q₂" => centreLabelSecond M xfer roots conj keep positive d lxfer hpc R


variable (hper : 2 < period)

local notation "LE" => leftEndProj M xfer roots conj keep positive d lxfer hpc R
local notation "DR" => DoubledNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R


local notation "RE" => rightEndProj M xfer roots conj keep positive d lxfer hpc R
local notation "NR" => numRight M xfer roots conj keep positive d lxfer hpc R
local notation "CP" => R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
local notation "LL" => liftL M xfer roots conj keep positive d hpc k
local notation "IW" => IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R
local notation "LW" => wordLeft M xfer roots conj keep positive d lxfer hpc R
local notation "A" => frobRegAlg R
local notation "NZ" => NumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R
local notation "INC" => InNumberedC M xfer roots conj keep positive d lxfer Wc R

set_option maxHeartbeats 2000000

/-- The further cut is a realisable orthogonal projection below the piece.
One closed central element implements it on the left and on the right. -/
def NumberedFurtherCut (x : Cs.X pieceSort) (Q : Matrix (Fin k × DW) (Fin k × DW) ℂ) : Prop :=
  let Y := GG x
  DR (Q * Y) ∧ (Q * Y)ᴴ = Q * Y ∧ (Q * Y) * (Q * Y) = Q * Y ∧
    Y * (Q * Y) = Q * Y ∧ (Q * Y) * Y = Q * Y ∧ Y * Q = Q * Y ∧
    ∃ z : Fin k → ℂ, RegAlgCentral A z ∧
      LW [] z ∈ Submodule.span ℂ {t : Matrix (LL []) (LL []) ℂ | IW t} ∧
      Q * Y = NL z * Y ∧ Q * Y = NR z * Y

/-- The left partial trace realises the selector on the left support. -/
theorem furtherCut_left_trace (x : Cs.X pieceSort) {r : ℂ} (hr : r ≠ 0)
    (hR : Codes.ptrR (GG x) = r • leftMulR A (LE (GG x)))
    {T : Matrix (Fin k × DW) (Fin k × DW) ℂ} {g : Fin k → ℂ}
    (hT : DR T) (hsel : T = NL g * GG x) :
    NZ (leftMulR A (regAlgProd A g (LE (GG x)))) := by
  have hptr := partialTraceNum_realisable M xfer roots conj keep positive d lxfer hpc hper R hT
  have heq : r⁻¹ • Codes.ptrR T = leftMulR A (regAlgProd A g (LE (GG x))) := by
    unfold numLeft at hsel
    rw [hsel, codes_ptrR_kron_one_mul, hR, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hr,
      one_smul, leftMulR_regAlgProd _ (frobRegAlg_assoc R)]
  rw [← heq]
  exact numberingRealisable_smul M xfer roots conj keep positive d lxfer hpc hper R hptr (inv_ne_zero hr)

/-- Projection and both absorption identities for a commuting centre label. -/
theorem furtherCut_projection (x : Cs.X pieceSort)
    {Q : Matrix (Fin k × DW) (Fin k × DW) ℂ}
    (hQ : DR Q) (hq : Qᴴ = Q) (hi : Q * Q = Q) (hc : GG x * Q = Q * GG x) :
    DR (Q * GG x) ∧ (Q * GG x)ᴴ = Q * GG x ∧
      (Q * GG x) * (Q * GG x) = Q * GG x ∧
      GG x * (Q * GG x) = Q * GG x ∧ (Q * GG x) * GG x = Q * GG x := by
  have hx := pieceProj_idem M xfer roots conj keep positive d lxfer hpc R x
  have hr : (Q * GG x) * GG x = Q * GG x := by rw [Matrix.mul_assoc, hx]
  have hl : GG x * (Q * GG x) = Q * GG x := by rw [← Matrix.mul_assoc, hc, hr]
  refine ⟨liftNumberingRealisable_mul M xfer roots conj keep positive d lxfer hpc hper R hQ
    (pieceProj_realisable M xfer roots conj keep positive d lxfer hpc hper R x), ?_, ?_, hl, hr⟩
  · rw [Matrix.conjTranspose_mul, hq, pieceProj_herm M xfer roots conj keep positive d lxfer hpc R x, hc]
  · rw [Matrix.mul_assoc, hl, ← Matrix.mul_assoc, hi]

end Family

end SymPlGH.Paper.Section15Steps
