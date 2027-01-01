module

public import SymPlGH.Paper.Section15PiecesChartSingleton

/-!
# Products of singleton lifts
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
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer Wc
set_option quotPrecheck false in
set_option hygiene false in
local notation "Obj" => LiftObj M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "Wd" => wordL M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Sg" => chartSingleLift M xfer roots conj keep positive d hpc k
set_option quotPrecheck false in
set_option hygiene false in
local notation "Pr" => chartPairLift M xfer roots conj keep positive d hpc k

/-- Adjoining the identity of a singleton on the right tensors with the identity
of the bundle, after erasing the empty tails. -/
theorem chartSingle_prod_right (B B' Z : Obj) (f : Matrix (Fin k × B'.L) (Fin k × B.L) ℂ) :
    liftWordProd M xfer roots conj keep positive d lxfer hpc R
      (f.submatrix (Sg B') (Sg B)) (1 : Matrix (LL k [Z]) (LL k [Z]) ℂ) =
    (f ⊗ₖ (1 : Matrix Z.L Z.L ℂ)).submatrix (Pr B' Z) (Pr B Z) := by
  have h := Matrix.submatrix_one_equiv (α := ℂ) (chartSingleWord M xfer roots conj keep positive d hpc Z)
  unfold liftWordProd
  rw [carriedPast_one, Matrix.mul_one, ← h]
  rfl

/-- Adjoining the identity of a singleton on the left carries the map past
that bundle, after erasing the empty tails. -/
theorem chartSingle_prod_left (Z B B' : Obj) (f : Matrix (Fin k × B'.L) (Fin k × B.L) ℂ) :
    liftWordProd M xfer roots conj keep positive d lxfer hpc R
      (1 : Matrix (LL k [Z]) (LL k [Z]) ℂ) (f.submatrix (Sg B') (Sg B)) =
    (carriedPast M xfer roots conj keep positive d lxfer hpc R (bundleJointCarrier lxfer Wc Z) f).submatrix
      (Pr Z B') (Pr Z B) := by
  rw [liftWordProd_single_left, carriedPast_eq_passOver]
  have h := passOver_submatrix (R.carrierPass (bundleJointCarrier lxfer Wc Z)) f
    (chartSingleWord M xfer roots conj keep positive d hpc B') (chartSingleWord M xfer roots conj keep positive d hpc B)
  exact congrArg (fun X => X.submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm) h

end SymPlGH.Paper.Section15Steps
