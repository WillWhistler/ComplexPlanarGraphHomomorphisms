module

public import SymPlGH.Paper.Section15PiecesChartSignedFibreAlgNorm
public import SymPlGH.Paper.Section15PiecesChartMulGram
public import SymPlGH.Paper.Section15PiecesChartFrob

/-!
# The norm of the unit on the pair of grade-zero factors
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



set_option linter.unusedSectionVars false


open SymPlGH.Paper.Section15

/-- Taking the tensor square preserves the equality between squared norm
of the unit and dimension.  The coordinate identification on the two
input loops need not be the identity. -/
theorem chart_pair_unit_norm {A B W : Type} [Fintype A] [Fintype B] [Fintype W]
    (I : Matrix A B ℂ) (e : W ≃ A × A) (u : Matrix A Unit ℂ)
    {s t : ℂ} (ht : t = s * s)
    (hn : ((s • (Iᴴ * u))ᴴ * (s • (Iᴴ * u))) () () = (Fintype.card B : ℂ)) :
    let w := (u ⊗ₖ u).submatrix e (fun _ : Unit => ((), ()))
    let y := t • (((I ⊗ₖ I).submatrix e id)ᴴ * w)
    (yᴴ * y) () () = (Fintype.card (B × B) : ℂ) := by
  intro w y
  let a := s • (Iᴴ * u)
  let f : Unit → Unit × Unit := fun _ => ((), ())
  have h : y = (a ⊗ₖ a).submatrix id f := by
    unfold y w a
    rw [Matrix.conjTranspose_submatrix, ← Matrix.submatrix_mul _ _ _ _ _ e.bijective,
      Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.smul_kronecker,
      Matrix.kronecker_smul, smul_smul, ht]
    rfl
  rw [h, Matrix.conjTranspose_submatrix,
    ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul]
  change (aᴴ * a) () () * (aᴴ * a) () () = _
  rw [show (aᴴ * a) () () = _ from hn, Fintype.card_prod, Nat.cast_mul]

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "BA" => gradeZeroAlgBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "UB" => unitBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "ZB" => centreBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "ULC" => unitLiftCol (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
  (positive := positive) (d := d) (hpc := hpc)


set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "η₀" => pairsUnit₀ d true (Z₀).X.incl

set_option quotPrecheck false in
set_option hygiene false in
local notation "s₀" => ((loopScale d true : ℝ) : ℂ)

theorem chart_pair_unit_norm_base :
    ((s₀ • η₀)ᴴ * (s₀ • η₀)) () () = (Fintype.card (Z₀).X.Xo : ℂ) := by
  have ht : s₀ = (zeroAlgScale M d)⁻¹ * (zeroAlgScale M d)⁻¹ := by
    rw [loopScale_eq, ← mul_inv, zeroAlgScale, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg _)]
    simp only [gradingOrder, Complex.ofReal_natCast]
  have ho : pairOnes d true = ((loopOnes d true) ⊗ₖ (loopOnes d true)).submatrix
      (pairSplit d true) (fun _ : Unit => ((), ())) := by
    ext i j
    exact (one_mul (1 : ℂ)).symm
  unfold pairsUnit₀
  rw [ho]
  exact chart_pair_unit_norm (BA).X.incl (pairSplit d true) (loopOnes d true) ht
    (zeroAlgUnit_norm M xfer roots conj keep positive d hpc)

end SymPlGH.Paper.Section15Steps

