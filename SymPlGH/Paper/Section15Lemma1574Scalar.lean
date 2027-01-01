module

public import SymPlGH.Paper.Section15PiecesChartSignedClosureScalar
public import SymPlGH.Paper.Section15Lemma1572ClauseFourAtCells

/-! # The carried left closure of a cut chart at the adjacent cut -/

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "V₀" => doubledCarrier M xfer roots conj keep positive d lxfer hpc

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false
set_option hygiene false

local notation "CP" => R.carrierPass V₀
local notation "G₇" => pieceProj M xfer roots conj keep positive d lxfer hpc R
local notation "PC₇" => pieceChartN M xfer roots conj keep positive d lxfer hpc R
local notation "NR₇" => numRight M xfer roots conj keep positive d lxfer hpc R
local notation "T₇" => fun e x a => Codes.ptrL (CP * (PC₇ e (G₇ x) a) * (CP)ᴴ)

/-- At the other end of the same cut piece the scalar is fixed by its full trace. -/
theorem ptrL_carried_pieceChartN_scalar (x : Cs.X pieceSort) {e f : Fin k → ℂ}
    (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hf : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R f)
    (hdiag : ClosedDiagramsScalarOn M xfer roots conj keep positive d lxfer hpc R f)
    (hrel : leftCut M xfer roots conj keep positive d lxfer hpc R e (G₇ x) =
      rightCut M xfer roots conj keep positive d lxfer hpc R f (G₇ x))
    (htr : (leftMulR (frobRegAlg R) e).trace = (leftMulR (frobRegAlg R) f).trace)
    (hne : (leftMulR (frobRegAlg R) e).trace ≠ 0)
    (a : Fin k × (Z₀).L → ℂ) {c : ℂ}
    (hR : Codes.ptrR (PC₇ e (G₇ x) a) = c • leftMulR (frobRegAlg R) e)
    (hTL : ∀ z, (T₇) e x a * leftMulR (frobRegAlg R) z = leftMulR (frobRegAlg R) z * (T₇) e x a)
    (hTR : ∀ z, (T₇) e x a * rightMulR (frobRegAlg R) z = rightMulR (frobRegAlg R) z * (T₇) e x a)
    (hTn : ∀ B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc, IsTwoLetterPart B.X →
      MatrixPassNatural (R.carrierPass (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) B))
        (R.carrierPass (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) B))
        ((T₇) e x a)) :
    (T₇) e x a = c • leftMulR (frobRegAlg R) f := by
  let Y := PC₇ e (G₇ x) a
  let T := Codes.ptrL (CP * Y * (CP)ᴴ)
  have hmult : Y * NR₇ f = Y := by
    unfold Y
    rw [pieceChartN_apply, hrel, rightCut, Matrix.mul_assoc,
      Matrix.mul_assoc (G₇ x) (NR₇ f) (NR₇ f),
      ← numRight_prod, hf.2.1]
  have hf' : leftMulR (frobRegAlg R) f = rightMulR (frobRegAlg R) f := hf.1
  have hTf : leftMulR (frobRegAlg R) f * T = T := by
    change leftMulR (frobRegAlg R) f * ((T₇) e x a) = (T₇) e x a
    rw [← hTL f, hf']
    change Codes.ptrL (CP * Y * (CP)ᴴ) * rightMulR (frobRegAlg R) f = T
    rw [← codes_ptrL_mul_one_kron, ← carried_rightCut, hmult]
  obtain ⟨b, hb⟩ := hdiag T hTL hTR hTn
  have hT : T = b • leftMulR (frobRegAlg R) f := by
    have h₁ : T = leftMulR (frobRegAlg R) (T *ᵥ (frobRegAlg R).unit) :=
      (eq_leftMulR_of_comm (frobRegAlg_assoc R) (frobRegAlg_mul_unit R) hTL hTR).1
    rw [regAlgProd_eq_leftMulR, Matrix.mulVec_mulVec, hTf] at hb
    rw [h₁, hb, leftMulR_smul']
  have ht : T.trace = (Codes.ptrR Y).trace := by
    rw [codes_trace_ptrR]
    exact (codes_trace_ptrL _).trans (trace_carried M xfer roots conj keep positive d lxfer hpc R Y)
  have hR' : Codes.ptrR Y = c • leftMulR (frobRegAlg R) e := hR
  rw [hT, hR', Matrix.trace_smul, Matrix.trace_smul, ← htr, smul_eq_mul, smul_eq_mul] at ht
  exact hT.trans (congrArg (fun r : ℂ => r • leftMulR (frobRegAlg R) f) (mul_right_cancel₀ hne ht))

end SymPlGH.Paper.Section15Steps

