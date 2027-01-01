module

public import SymPlGH.Paper.Section15PiecesChartSignedScalar

/-!
# Scalar compression and the physical Gram form
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Classical
open scoped Matrix
set_option autoImplicit false
variable {I J : Type} [Fintype I] [Fintype J]

/-- Transfer a scalar compression in equivalent coordinates to the diagonal form
on a physical subspace. The end projection may be removed on that subspace. -/
theorem chart_compressed_form (w : J ≃ I) (P L G : Matrix I I ℂ)
    (hi : P * P = P) (hh : Pᴴ = P) (hl : L * P = P) (hc : L * G = G * L)
    (c : ℂ) (h : P.submatrix w w * (L * G).submatrix w w * P.submatrix w w = c • P.submatrix w w) :
    ∀ a ∈ LinearMap.range (Matrix.toLin' P), star a ⬝ᵥ G *ᵥ a = c * (star a ⬝ᵥ a) := by
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv] at h
  have he : P * G * P = c • P := by
    rw [hc, Matrix.mul_assoc P, Matrix.mul_assoc G, hl, ← Matrix.mul_assoc] at h
    ext i j
    simpa [Matrix.submatrix_apply] using congrFun (congrFun h (w.symm i)) (w.symm j)
  intro a ha
  have hfix : P *ᵥ a = a := by
    obtain ⟨u, rfl⟩ := ha
    change P *ᵥ (P *ᵥ u) = P *ᵥ u
    rw [Matrix.mulVec_mulVec, hi]
  have hstar : star a ᵥ* P = star a := by
    rw [← hh, ← Matrix.star_mulVec, hfix]
  have H := congrArg (fun A => star a ⬝ᵥ A *ᵥ a) he
  rwa [← Matrix.mulVec_mulVec, hfix, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, hstar, Matrix.smul_mulVec, hfix, dotProduct_smul, smul_eq_mul] at H
end SymPlGH.Paper.Section15Steps

