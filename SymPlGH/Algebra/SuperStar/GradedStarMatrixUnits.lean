module

public import SymPlGH.Algebra.SuperStar.StarMatrixUnits
public import SymPlGH.Algebra.SuperStar.MatrixChartParity

/-!
# Homogeneous matrix units of the graded blocks of a finite `*`-superalgebra

Section 17 (homogeneous matrix units, a matrix unit having total parity `p_i + p_j + e`; the M-blocks
`M_(p|t) = Mat_n` with `θ = Ad κ`, `κ = diag(I_p, -I_t)`; all `D_i` are one number `D`).

Let `A` be a finite `*`-superalgebra whose graded blocks (`EvenBlocks`) are of matrix type with one dimension `s²`
and with the parity of trace `(Σ_i (-1)^{π_i})²` for one pattern `π` of parities of `ℂ^s`. Each standard block
corner is graded-simple of square dimension, so it has a unitary graded matrix chart (`exists_matrixChart`), which can
be taken with the parities `π` (`MatrixChart.ofTrace`). The images of the matrix units `E_pq` in the blocks are
matrix units of the blocks (`StarMatrixUnits`), the diagonal ones of a block sum to its unit, and `E_pq` has the
degree `π_p + π_q` (`exists_gradedStarMatrixUnits`): the inclusion of a block corner carries its parity to the
parity of `A`, the block being even and central (`γ_mulVec_V`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra

open Matrix SymPlGH.Algebra.Super
open scoped BigOperators

variable {A : FinSuperStarAlgebra}

/-- **The scaled matrix units of a graded chart of a rescaled algebra are homogeneous** of the degrees
`π_p + π_q`. -/
theorem γ_scaledUnit {C : FinSuperStarAlgebra} (c : ℝ) (hc : c ≠ 0) {s : ℕ} {par : Fin s → ZMod 2}
    (ch : MatrixChart (C.rescale c hc) s par) (p q : Fin s) :
    C.γ *ᵥ scaledUnit c hc ch p q = sgn (par p + par q) • scaledUnit c hc ch p q := by
  have h := ch.parity (Matrix.single p q (1 : ℂ))
  rw [gradingOp_conj_single, matCoords_smul, mulVec_smul, ← sgn_add] at h
  unfold scaledUnit
  rw [mulVec_smul, smul_comm]
  exact congrArg ((c : ℂ)⁻¹ • ·) h

namespace EvenBlocks

variable (Z : A.EvenBlocks)

/-- **The inclusion of a block corner carries its parity to the parity of the algebra.** -/
theorem γ_mulVec_V (l : Fin Z.r) (y : Fin (Z.k l) → ℂ) :
    A.γ *ᵥ (Z.V l *ᵥ y) = Z.V l *ᵥ ((Z.blockCorner l).γ *ᵥ y) := by
  have hc : A.γ * A.leftMat (Z.z l) = A.leftMat (Z.z l) * A.γ := by
    refine ext_iff_mulVec.mpr fun v => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, leftMat_mulVec, leftMat_mulVec]
    have h := A.even (Z.z l) v
    rw [(Z.central l).1] at h
    exact h
  change A.γ *ᵥ (Z.V l *ᵥ y) = Z.V l *ᵥ (((Z.V l)ᴴ * A.γ * Z.V l) *ᵥ y)
  have hm : Z.V l * ((Z.V l)ᴴ * A.γ * Z.V l) = A.γ * Z.V l := by
    calc Z.V l * ((Z.V l)ᴴ * A.γ * Z.V l) = (Z.V l * (Z.V l)ᴴ) * A.γ * Z.V l := by
          simp only [Matrix.mul_assoc]
      _ = A.γ * (Z.V l * ((Z.V l)ᴴ * Z.V l)) := by
          rw [Z.range l, ← hc, ← Z.range l]; simp only [Matrix.mul_assoc]
      _ = A.γ * Z.V l := by rw [Z.iso l, Matrix.mul_one]
  rw [mulVec_mulVec, mulVec_mulVec, hm]

/-- **The matrix units of a block in a graded chart are homogeneous** of the degrees `π_p + π_q`. -/
theorem γ_blockUnit (l : Fin Z.r) {s : ℕ} {par : Fin s → ZMod 2}
    (ch : MatrixChart (Z.blockCorner l).standardize s par) (p q : Fin s) :
    A.γ *ᵥ Z.blockUnit l ch p q = sgn (par p + par q) • Z.blockUnit l ch p q := by
  unfold blockUnit
  rw [γ_mulVec_V, γ_scaledUnit _ _ ch p q, mulVec_smul]

end EvenBlocks

end SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra
