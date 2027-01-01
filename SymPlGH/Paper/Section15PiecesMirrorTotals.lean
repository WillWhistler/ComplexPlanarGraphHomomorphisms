module

public import SymPlGH.Paper.Section15Lemma1572ClauseFive
public import SymPlGH.Paper.Section15Lemma1572ClauseOne

/-!
# Equality of the totals of the two end projections of the pieces
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Classical
open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

open SymPlGH.Evaluation.Odd.Codes
open scoped ComplexOrder

/-- The two closures of a resolution of the identity have the same total after passage. -/
private theorem mirror_closures {X Y Z : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z] (G : X → Matrix (Z × Y) (Z × Y) ℂ)
    (P : Matrix (Y × Z) (Z × Y) ℂ) (hG : ∑ x, G x = 1) (hu : P * Pᴴ = 1) :
    (∑ x, Codes.ptrR (G x)) = ∑ x, Codes.ptrL (P * G x * Pᴴ) := by
  have hP : ∑ x, P * G x * Pᴴ = 1 := by
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, hG, Matrix.mul_one, hu]
  ext i j
  simp only [Matrix.sum_apply, Codes.ptrR, Codes.ptrL, Matrix.of_apply]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Matrix.sum_apply, ← Matrix.sum_apply, hG, hP]
  simp [Matrix.one_apply]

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

local notation "G₀" => pieceProj M xfer roots conj keep positive d lxfer hpc R
local notation "cP" => R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
local notation "L₀" => leftEndProj M xfer roots conj keep positive d lxfer hpc R
local notation "R₀'" => rightEndProj M xfer roots conj keep positive d lxfer hpc R

/-- The common nonzero closure factor and the resolution of the doubled wire by the
pieces imply equality of the sums of their left and right end projections. -/
theorem mirror_totals (dd : ℂ) (hr : dd ≠ 0)
    (hR : ∀ x, Codes.ptrR (G₀ x) = dd • leftMulR (frobRegAlg R) (L₀ (G₀ x)))
    (hL : ∀ x, Codes.ptrL (cP * G₀ x * (cP)ᴴ) = dd • leftMulR (frobRegAlg R) (R₀' (G₀ x))) :
    (∑ x, L₀ (G₀ x)) = ∑ x, R₀' (G₀ x) := by
  have hG : ∑ x, G₀ x = 1 :=
    (pieceLabelProjections M xfer roots conj keep positive d lxfer hpc R).2.2.1
  have hu : cP * (cP)ᴴ = 1 := (R.carrierPass_unitary _).2
  have ht := mirror_closures G₀ cP hG hu
  simp only [hR, hL, ← Finset.smul_sum] at ht
  have hv := congrArg (fun A => A *ᵥ (frobRegAlg R).unit) (smul_right_injective _ hr ht)
  simpa only [Matrix.sum_mulVec, eq_leftMulR_mulVec_unit (frobRegAlg_mul_unit R)] using hv

end SymPlGH.Paper.Section15Steps
