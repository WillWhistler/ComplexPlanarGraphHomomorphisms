module

public import SymPlGH.Core.PoweredSourceCubeCalibration
public import Mathlib.Tactic.FieldSimp

/-!
# The overlap on the occupied power-range charts

The tested columns are the cut class vector and the conjugate
row of the original power. Both are read before normalizing
their lengths. The two support projections disappear on a
supported ratio vector, and an orthogonal ratio contributes zero.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix Classical

variable {C X : Type*} [Fintype C] [Fintype X]

local notation "n" => (Fintype.card C : ℂ)

/-- The ratio column read at a fixed left input and output. -/
def poweredLeftRatio (A B : Matrix C C ℂ) (z k : C) : C → ℂ :=
  fun y => star (A z y) * B k y

/-- The ratio row read at a fixed right input and output. -/
def poweredRightRatio (A B : Matrix C C ℂ) (w l : C) : C → ℂ :=
  fun x => A x w * star (B x l)

/-- The tested left column on the occupied right carrier chart. -/
def poweredLeftVerification (D : Matrix C C ℂ) (J : Matrix C X ℂ) (f : C) : X → ℂ :=
  Jᴴ *ᵥ (Dᴴ *ᵥ Pi.single f 1)

/-- The corresponding original right colour read on the carrier. -/
def poweredRightVerification (J : Matrix C X ℂ) (c : C) : X → ℂ :=
  Jᴴ *ᵥ Pi.single c 1

private theorem chartInner (J : Matrix C X ℂ) (u v : C → ℂ) :
    star (Jᴴ *ᵥ u) ⬝ᵥ (Jᴴ *ᵥ v) = star u ⬝ᵥ ((J * Jᴴ) *ᵥ v) := by
  rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec]

private theorem move_adjoint (G : Matrix C C ℂ) (u v : C → ℂ) :
    star u ⬝ᵥ (Gᴴ *ᵥ v) = star (G *ᵥ u) ⬝ᵥ v := by
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec]

/-- The two verification columns overlap in the entry of the
original power connecting their physical labels. -/
theorem poweredVerification_overlap
    (D : Matrix C C ℂ) (J : Matrix C X ℂ) (rightSupport : D * (J * Jᴴ) = D)
    (f c : C) :
    star (poweredRightVerification J c) ⬝ᵥ poweredLeftVerification D J f = star (D f c) := by
  have rightAdj : (J * Jᴴ) * Dᴴ = Dᴴ := by
    have mate := congrArg Matrix.conjTranspose rightSupport
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using mate
  rw [poweredRightVerification, poweredLeftVerification, chartInner, Matrix.mulVec_mulVec,
    rightAdj, Pi.star_single, star_one, single_one_dotProduct, Matrix.mulVec_single_one,
    Matrix.col_apply, Matrix.conjTranspose_apply]

private theorem rankOne_overlap (q v w p : X → ℂ) (s t : ℂ) :
    star q ⬝ᵥ (((s • vecMulVec v (star v)) * (t • vecMulVec w (star w))) *ᵥ p) =
      (s * t) * ((star q ⬝ᵥ v) * (star v ⬝ᵥ w) * (star w ⬝ᵥ p)) := by
  have act (a b : X → ℂ) : vecMulVec a (star a) *ᵥ b = (star a ⬝ᵥ b) • a := by
    rw [Matrix.vecMulVec_mulVec]
    funext x
    exact mul_comm _ _
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec, act w p, Matrix.mulVec_smul, act v w]
  simp only [dotProduct_smul, smul_eq_mul]
  ring

/-- The two actual rank-one blocks between the verification
columns have the overlap needed for calibration. The support
alternatives apply to each original ratio at its own shore. -/
theorem poweredVerification_twoBlocks
    (D : Matrix C C ℂ) (J K : Matrix C X ℂ) (width : ℕ)
    (orderLive : n ≠ 0) (widthLive : (width : ℂ) ≠ 0)
    (rightSupport : D * (J * Jᴴ) = D) (leftSupport : (K * Kᴴ) * D = D)
    (leftGram : D * Dᴴ = (n * (width : ℂ)) • (K * Kᴴ))
    (rho sigma : C → ℂ)
    (rhoSupport : (J * Jᴴ) *ᵥ rho = rho ∨ (J * Jᴴ) *ᵥ rho = 0)
    (sigmaSupport : (K * Kᴴ) *ᵥ sigma = sigma ∨ (K * Kᴴ) *ᵥ sigma = 0)
    (f c : C) :
    let v := Jᴴ *ᵥ rho
    let w := Jᴴ *ᵥ (Dᴴ *ᵥ sigma)
    let L := n⁻¹ • vecMulVec v (star v)
    let R := ((n^2) * (width : ℂ))⁻¹ • vecMulVec w (star w)
    star (poweredRightVerification J c) ⬝ᵥ ((L * R) *ᵥ poweredLeftVerification D J f) =
      (n^2)⁻¹ * (rho c * (star (D *ᵥ rho) ⬝ᵥ sigma) * star (sigma f)) := by
  intro v w L R
  let Q := J * Jᴴ
  let P := K * Kᴴ
  let testL := poweredLeftVerification D J f
  let testR := poweredRightVerification J c
  have Qadj : Q * Dᴴ = Dᴴ := by
    have h := congrArg Matrix.conjTranspose rightSupport
    simpa only [Q, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using h
  have Padj : Dᴴ * P = Dᴴ := by
    have h := congrArg Matrix.conjTranspose leftSupport
    simpa only [P, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using h
  have pHerm : Pᴴ = P := by
    simp only [P, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have first : star testR ⬝ᵥ v = (Q *ᵥ rho) c := by
    change star (Jᴴ *ᵥ Pi.single c 1) ⬝ᵥ (Jᴴ *ᵥ rho) = _
    rw [chartInner, Pi.star_single, star_one, single_one_dotProduct]
  have middle : star v ⬝ᵥ w = star (D *ᵥ rho) ⬝ᵥ sigma := by
    change star (Jᴴ *ᵥ rho) ⬝ᵥ (Jᴴ *ᵥ (Dᴴ *ᵥ sigma)) = _
    rw [chartInner, Matrix.mulVec_mulVec, Qadj, move_adjoint]
  have last : star w ⬝ᵥ testL = (n * (width : ℂ)) * star ((P *ᵥ sigma) f) := by
    change star (Jᴴ *ᵥ (Dᴴ *ᵥ sigma)) ⬝ᵥ (Jᴴ *ᵥ (Dᴴ *ᵥ Pi.single f 1)) = _
    rw [chartInner, Matrix.mulVec_mulVec, Qadj, ← move_adjoint Dᴴ,
      Matrix.conjTranspose_conjTranspose, Matrix.mulVec_mulVec, leftGram, Matrix.smul_mulVec]
    rw [dotProduct_smul, smul_eq_mul]
    have read : star sigma ⬝ᵥ (P *ᵥ Pi.single f 1) = star ((P *ᵥ sigma) f) := by
      calc
        _ = star sigma ⬝ᵥ (Pᴴ *ᵥ Pi.single f 1) := by rw [pHerm]
        _ = _ := by rw [move_adjoint, dotProduct_single_one, Pi.star_apply]
    change (n * (width : ℂ)) * (star sigma ⬝ᵥ (P *ᵥ Pi.single f 1)) = _
    rw [read]
  change star testR ⬝ᵥ (((n⁻¹ • vecMulVec v (star v)) *
    (((n^2) * (width : ℂ))⁻¹ • vecMulVec w (star w))) *ᵥ testL) = _
  rw [rankOne_overlap, first, middle, last]
  rcases rhoSupport with rhoKept | rhoZero
  · rcases sigmaSupport with sigmaKept | sigmaZero
    · rw [rhoKept, sigmaKept]
      field_simp [orderLive, widthLive]
    · have zero : Dᴴ *ᵥ sigma = 0 := by
        rw [← Padj, ← Matrix.mulVec_mulVec, sigmaZero, Matrix.mulVec_zero]
      rw [← move_adjoint, zero, dotProduct_zero]
      ring
  · have zero : D *ᵥ rho = 0 := by
      rw [← rightSupport, ← Matrix.mulVec_mulVec, rhoZero, Matrix.mulVec_zero]
    rw [zero, star_zero, zero_dotProduct]
    ring

/-- Read the middle pairing as a finite sum over the two original
shores of the literal power bundle. -/
theorem poweredCubeOverlap_eq_twoRatios
    (A B D : Matrix C C ℂ) (f c z k w l : C) :
    poweredSourceCubeOverlap A B D f c z k w l =
      poweredLeftRatio A B z k c *
        (star (D *ᵥ poweredLeftRatio A B z k) ⬝ᵥ poweredRightRatio A B w l) *
        star (poweredRightRatio A B w l f) := by
  unfold poweredSourceCubeOverlap
  congr 2
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, poweredLeftRatio, poweredRightRatio, star_sum,
    star_mul, star_star, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

end SymPlGH.CopyPartition
