module

public import SymPlGH.Paper.Section15Lemma1572ClauseFourAtCells

/-!
# Lemma 15.74. Partial trace of a carried operator

The two commutations of a carried partial trace hold separately for any operator
that commutes with the corresponding action of the numbering algebra.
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
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes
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

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

local notation "DW" => strType q [false, true]

set_option quotPrecheck false in
set_option hygiene false in
local notation "CP" => R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)

/-- If the operator commutes with the left action, its carried partial trace commutes
with left multiplication. -/
theorem ptrL_carried_comm_leftMulR (K : Matrix (Fin k × DW) (Fin k × DW) ℂ)
    (hL : ∀ v, K * numLeft M xfer roots conj keep positive d lxfer hpc R v =
      numLeft M xfer roots conj keep positive d lxfer hpc R v * K) (z : Fin k → ℂ) :
    Codes.ptrL (CP * K * (CP)ᴴ) * leftMulR (frobRegAlg R) z =
      leftMulR (frobRegAlg R) z * Codes.ptrL (CP * K * (CP)ᴴ) := by
  let V := doubledCarrier M xfer roots conj keep positive d lxfer hpc
  exact ptrCarried_conj_comm_leftMulM (Cs.compMul R.ι) CP (R.carrierPass_unitary V).1
    (R.carrierPass_unitary V).2 (frameSwap_doubled_unitary M xfer roots conj keep positive d lxfer hpc R)
    (R.carrierPass_natural_mul V) K (fun i => (hL (Pi.single i 1)).symm) z

/-- If the operator commutes with the right action, its carried partial trace commutes
with right multiplication. -/
theorem ptrL_carried_comm_rightMulR (K : Matrix (Fin k × DW) (Fin k × DW) ℂ)
    (hR : ∀ v, K * numRight M xfer roots conj keep positive d lxfer hpc R v =
      numRight M xfer roots conj keep positive d lxfer hpc R v * K) (z : Fin k → ℂ) :
    Codes.ptrL (CP * K * (CP)ᴴ) * rightMulR (frobRegAlg R) z =
      rightMulR (frobRegAlg R) z * Codes.ptrL (CP * K * (CP)ᴴ) := by
  rw [← codes_ptrL_mul_one_kron, ← codes_ptrL_one_kron_mul, ← carried_rightCut, ← carried_numRight_mul, hR z]

end SymPlGH.Paper.Section15Steps
