module

public import SymPlGH.Paper.Section15PiecesT2_1572StringChartDefs

/-!
# Lemma 15.75 · Separating the first unit coefficient of a string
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
local notation "B₀" => chartSlices M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "DW" => strType q [false, true]

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "U₀" => bundleJointCarrier lxfer Wc Z₀
set_option quotPrecheck false in
set_option hygiene false in
local notation "V₀" => doubledCarrier M xfer roots conj keep positive d lxfer hpc


set_option quotPrecheck false in
set_option hygiene false in
local notation "Wd" => fun n => wordL M xfer roots conj keep positive d hpc (zeroWord M xfer roots conj keep positive d hpc n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Su" =>  stringUnitVec M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Lc" => letterChart M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Pr" => pieceProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Sc" => stringChartCore M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ps" => pieceString M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Uw" => unitVecW M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Pa" => passBlockDW M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Zw" => zeroWord M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ap" => afterPassDW M xfer roots conj keep positive d lxfer hpc R

set_option maxHeartbeats 1200000 in
/-- In the product unit, the first letter contracts against the first piece and the remaining
coordinates supply precisely the coefficients for the passage through that piece. -/
theorem chart_letter_vec (x : Cs.X pieceSort) (u : (Z₀).L → ℂ)
    (hltr : ∑ l, u l • Lc x (frobRegAlg R).unit l = Pr x)
    (hsm : ∀ (c : ℂ) (a : Fin k → ℂ) (l : (Z₀).L), Lc x (c • a) l = c • Lc x a l)
    {T : Type} [Fintype T] [DecidableEq T] (n : ℕ)
    (K : (Wd) n → Matrix ((Fin k × DW) × T) ((Fin k × DW) × T) ℂ) :
    (∑ l, ∑ w : (Wd) n, (Lc x (fun i => chartPure (frobRegAlg R).unit (Su u (n+1)) (i, (l,w))) l ⊗ₖ
      (1 : Matrix T T ℂ)) * K w) =
    (Pr x ⊗ₖ (1 : Matrix T T ℂ)) * (∑ w, Su u n w • K w) := by
  have he (l : (Z₀).L) (w : (Wd) n) :
      (fun i => chartPure (frobRegAlg R).unit (Su u (n+1)) (i, (l,w))) =
        u l • Su u n w • (frobRegAlg R).unit := by
    funext i
    simp only [chartPure, stringUnitVec, Pi.smul_apply, smul_eq_mul]
    ring
  rw [← hltr, sum_kronecker_place, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [he, hsm, hsm, Matrix.smul_kronecker, Matrix.smul_kronecker,
    Matrix.smul_kronecker, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul]

end SymPlGH.Paper.Section15Steps

