module

public import SymPlGH.Core.Checkerboard.CheckerboardEncoderConjugationSquare
public import SymPlGH.Core.Checkerboard.CheckerboardSourceCopyNaturality
public import SymPlGH.Problem.Checkerboard.CheckerboardMatrixCopyAlgebra
public import SymPlGH.Problem.Native.NativeMatrixReaderNaturality

/-!
# The two source passages of a checkerboard current

Matrix multiplication lets the diagonal inclusion move at its
own source on either side of the current. The two resulting chart
identities give the source cube by cancellation of the right chart.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.CopyPartition Matrix
open scoped Matrix Classical Kronecker

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]

omit [DecidableEq I] in
private theorem sourceCube_of_carrierBlocks
    (S T : Matrix (I × I) (I × I) ℂ)
    (own opposite : Matrix (X × I) (I × X) ℂ)
    (blocks : ∀ z y, passageBlock (successiveCarrierPassage own T) z y * opposite =
      opposite * passageBlock (successiveCarrierPassage S own) z y) :
    successiveCablePassage opposite own * (S ⊗ₖ (1 : Matrix X X ℂ)) =
      ((1 : Matrix X X ℂ) ⊗ₖ T) * successiveCablePassage own opposite := by
  apply (checkerboardSourceCube_iff_blocks opposite own S T).mpr
  intro b z y x
  ext i k
  have left :
      (opposite * passageBlock (successiveCarrierPassage S own) z y) (i,b) (x,k) =
        (∑ p : I × I, S p (y,x) • (passageBlock opposite b p.1 * passageBlock own z p.2)) i k := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [passageBlock, successiveCarrierPassage_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Fintype.sum_prod_type, Matrix.mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun j _ => by ring
  have right :
      (passageBlock (successiveCarrierPassage own T) z y * opposite) (i,b) (x,k) =
        (∑ p : I × I, T (b,z) p • (passageBlock own p.1 y * passageBlock opposite p.2 x)) i k := by
    let term (h a : I) (j : X) := T (b,z) (h,a) * (own (i,h) (y,j) * opposite (j,a) (x,k))
    calc
      _ = ∑ j : X, ∑ a : I, ∑ h : I, term h a j := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        simp only [passageBlock, successiveCarrierPassage_apply, Finset.sum_mul, term]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun h _ => by ring
      _ = ∑ j : X, ∑ p : I × I, term p.1 p.2 j := by
        simp only [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ p : I × I, ∑ j : X, term p.1 p.2 j := Finset.sum_comm
      _ = _ := by
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
          Finset.mul_sum, term, passageBlock]
  rw [← left, ← right, blocks]

variable [Nonempty I]

omit [DecidableEq X] in
/-- The two charts of the current are natural for the mixed
cable, with the same-source diagonal on the corresponding side. -/
theorem checkerboardCurrentCharts_mixedBlocks
    {H₀ H₁ : Matrix I I ℂ} (h₀ : H₀.IsHadamard) (h₁ : H₁.IsHadamard)
    (scale : ℂ) (J : Matrix (I × I) X ℂ) (own : Matrix (X × I) (I × X) ℂ)
    (slide : ∀ z y,
      passageBlock (mixedProbePassage (checkerboardSourceCrossing H₀) (checkerboardSourceCrossing H₁)) z y * J =
        J * passageBlock own z y) :
    let S₀ := checkerboardSourceCrossing H₀
    let S₁ := checkerboardSourceCrossing H₁
    let cross := mixedProbePassage S₀ S₁
    (∀ z y, passageBlock cross z y * checkerboardCurrentLeftChart scale J =
      checkerboardCurrentLeftChart scale J * passageBlock (successiveCarrierPassage S₀ own) z y) ∧
    (∀ z y, passageBlock cross z y * checkerboardCurrentRightChart scale J =
      checkerboardCurrentRightChart scale J * passageBlock (successiveCarrierPassage own S₁) z y) := by
  intro S₀ S₁ cross
  let leftCross := mixedProbePassage S₀ S₀
  let rightCross := mixedProbePassage S₁ S₁
  let δ : Matrix (I × I) I ℂ := coordinateCopy
  let μ : Matrix (I × I) ((I × I) × (I × I)) ℂ := matrixHostProductMatrix
  have leftRes := passageBlock_rowResolution S₀ (checkerboardSourceCrossing_unitary h₀).2
    (checkerboardSourceCrossing_block_hermitian H₀)
  have rightRes := passageBlock_rowResolution S₁ (checkerboardSourceCrossing_unitary h₁).2
    (checkerboardSourceCrossing_block_hermitian H₁)
  have leftDiag := (matrixCarrierNaturality_iff_block S₀ leftCross δ).mp
    (checkerboardSourceCrossing_coordinateCopy h₀)
  have rightDiag := (matrixCarrierNaturality_iff_block S₁ rightCross δ).mp
    (checkerboardSourceCrossing_coordinateCopy h₁)
  have leftMul := (matrixCarrierNaturality_iff_block (successiveCarrierPassage leftCross cross) cross μ).mp
    (matrixHostProduct_naturalOf_mixedProbe S₀ S₀ S₁ leftRes)
  have rightMul := (matrixCarrierNaturality_iff_block (successiveCarrierPassage cross rightCross) cross μ).mp
    (matrixHostProduct_naturalOf_mixedProbe S₀ S₁ S₁ rightRes)
  have leftChart : checkerboardCurrentLeftChart scale J = scale • (μ * (δ ⊗ₖ J)) := by
    calc
      _ = scale • checkerboardCurrentLeftChart 1 J := by simp [checkerboardCurrentLeftChart]
      _ = _ := congrArg (scale • ·) (matrixHostProduct_coordinateCopy_left J).symm
  have rightChart : checkerboardCurrentRightChart scale J = scale • (μ * (J ⊗ₖ δ)) := by
    calc
      _ = scale • checkerboardCurrentRightChart 1 J := by simp [checkerboardCurrentRightChart]
      _ = _ := congrArg (scale • ·) (matrixHostProduct_coordinateCopy_right J).symm
  constructor
  · intro z y
    have move := successiveCarrierPassage_hostChart_slide leftCross cross S₀ own δ J leftDiag slide z y
    rw [leftChart, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, leftMul,
      Matrix.mul_assoc, move, ← Matrix.mul_assoc]
  · intro z y
    have move := successiveCarrierPassage_hostChart_slide cross rightCross own S₁ J δ slide rightDiag z y
    rw [rightChart, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, rightMul,
      Matrix.mul_assoc, move, ← Matrix.mul_assoc]

/-- The original mixed restriction and the change between the two
current charts satisfy the source cube at the two given sources. -/
theorem checkerboard_current_source_cube
    {H₀ H₁ : Matrix I I ℂ} (h₀ : H₀.IsHadamard) (h₁ : H₁.IsHadamard)
    (scale : ℂ) (J : Matrix (I × I) X ℂ) (own opposite : Matrix (X × I) (I × X) ℂ)
    (slide : ∀ z y,
      passageBlock (mixedProbePassage (checkerboardSourceCrossing H₀) (checkerboardSourceCrossing H₁)) z y * J =
        J * passageBlock own z y)
    (rightIso : (checkerboardCurrentRightChart scale J)ᴴ * checkerboardCurrentRightChart scale J = 1)
    (chart : checkerboardCurrentRightChart scale J * opposite = checkerboardCurrentLeftChart scale J) :
    successiveCablePassage opposite own * (checkerboardSourceCrossing H₀ ⊗ₖ (1 : Matrix X X ℂ)) =
      ((1 : Matrix X X ℂ) ⊗ₖ checkerboardSourceCrossing H₁) * successiveCablePassage own opposite := by
  apply sourceCube_of_carrierBlocks
  obtain ⟨left, right⟩ := checkerboardCurrentCharts_mixedBlocks h₀ h₁ scale J own slide
  intro z y
  let F := checkerboardCurrentRightChart scale J
  let A := passageBlock (successiveCarrierPassage (checkerboardSourceCrossing H₀) own) z y
  let B := passageBlock (successiveCarrierPassage own (checkerboardSourceCrossing H₁)) z y
  let K := passageBlock (mixedProbePassage (checkerboardSourceCrossing H₀) (checkerboardSourceCrossing H₁)) z y
  have braid : F * (B * opposite) = F * (opposite * A) := by
    change F * opposite = _ at chart
    have leftRead : K * checkerboardCurrentLeftChart scale J = checkerboardCurrentLeftChart scale J * A := left z y
    have rightRead : K * F = F * B := right z y
    rw [← Matrix.mul_assoc F, ← rightRead, Matrix.mul_assoc, chart, leftRead, ← chart, Matrix.mul_assoc]
  have cancel := congrArg (fun M : Matrix (I × I) (I × X) ℂ => Fᴴ * M) braid
  change Fᴴ * F = 1 at rightIso
  simpa only [← Matrix.mul_assoc Fᴴ F, rightIso, Matrix.one_mul] using cancel

end SymPlGH.TwoSorted
