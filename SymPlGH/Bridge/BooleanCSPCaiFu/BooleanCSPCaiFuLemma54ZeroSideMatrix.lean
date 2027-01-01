module

public import SymPlGH.Bridge.BooleanCSPCaiFuTheorem55.BooleanCSPCaiFuTheorem55ZeroTopOuterAlgebra

/-!
# Cai–Fu Lemma 5.4, the zero-side matrix case

The source's first branch has outer block `[[1,0],[c,d]]`. Its
two weighted unary actions are `u=1/d`, `v=-2/d`. The triple chain
then clears the lower-left entry while retaining the nonzero
opposite determinant relation. This file proves the exact ordered
two-by-two algebra; the physical triple-chain identification is a
separate source obligation.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open scoped Matrix

variable {K : Type} [Field K] [CharZero K]

/-- The matrix `[[1, 0], [c, d]]`. -/
def caiFuLemma54OuterZeroB (c d : K) : Matrix (Fin 2) (Fin 2) K :=
  !![1, 0; c, d]

/-- The matrix `[[1, 0], [c u, d u v]]`. -/
def caiFuLemma54OuterZeroBWeighted (c d u v : K) : Matrix (Fin 2) (Fin 2) K :=
  !![1, 0; c * u, d * u * v]

/-- The matrix `[[α, β], [γ, δ]]`. -/
def caiFuLemma54InnerBlock (α β γ δ : K) : Matrix (Fin 2) (Fin 2) K :=
  !![α, β; γ, δ]

/-- The matrix `[[α u, β u v], [γ, δ v]]`. -/
def caiFuLemma54InnerWeighted (α β γ δ u v : K) :
    Matrix (Fin 2) (Fin 2) K :=
  !![α * u, β * u * v; γ, δ * v]

/-- The ordered outer triple product clears both off-diagonal
entries with the literal nonzero weights chosen in Lemma 5.4(A). -/
theorem caiFuLemma54ZeroB_outerTriple
    (c d : K) (hd : d ≠ 0) :
    let u := d⁻¹
    let v := -(2 : K) * d⁻¹
    caiFuLemma54OuterZeroB c d * caiFuLemma54OuterZeroBWeighted c d u v *
      caiFuLemma54OuterZeroB c d =
      !![1, 0; 0, -(2 : K) * d] := by
  have hd1 : d * d⁻¹ = (1 : K) := mul_inv_cancel₀ hd
  have hdc : d * (c * d⁻¹) = c := by
    calc
      d * (c * d⁻¹) = c * (d * d⁻¹) := by ring
      _ = c := by rw [hd1]; ring
  have hd2 : d * (d * d⁻¹ * ((2 : K) * d⁻¹)) = 2 := by
    calc
      d * (d * d⁻¹ * ((2 : K) * d⁻¹)) =
          (d * d⁻¹) * ((2 : K) * (d * d⁻¹)) := by ring
      _ = 2 := by rw [hd1]; ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp_rw [Matrix.mul_apply]
  all_goals simp [caiFuLemma54OuterZeroB,
    caiFuLemma54OuterZeroBWeighted, Fin.sum_univ_two]
  all_goals simp [hdc, hd2]
  all_goals ring

omit [CharZero K] in
/-- The determinant of the weighted middle inner block is the
original determinant times `uv`, so the three-copy inner block has
the cube relation used in the paper. -/
theorem caiFuLemma54_innerTriple_det
    (α β γ δ u v : K) :
    (caiFuLemma54InnerBlock α β γ δ *
      caiFuLemma54InnerWeighted α β γ δ u v *
      caiFuLemma54InnerBlock α β γ δ).det =
      (α * δ - β * γ) ^ 3 * (u * v) := by
  rw [Matrix.det_mul, Matrix.det_mul]
  simp_rw [Matrix.det_fin_two]
  simp [caiFuLemma54InnerBlock, caiFuLemma54InnerWeighted]
  ring

end SymPlGH.Bridge
