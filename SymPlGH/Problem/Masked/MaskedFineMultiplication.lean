module

public import SymPlGH.Core.VectorizedMatrixMultiplication
public import SymPlGH.Problem.Masked.MaskedFineHostAlgebra

@[expose] public section

attribute [local simp] Function.swap

/-!
# Restrict ordinary host multiplication to the fine chart
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open SymPlGH Matrix
open scoped Classical Matrix Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {C : MaskedHadamardClassNumbering H S} {D : MaskedHadamardClassNumbering Hᵀ T}

/-- The middle crossing followed by the two coordinate products. -/
def fineHostMultiplication (C : MaskedHadamardClassNumbering H S)
    (D : MaskedHadamardClassNumbering Hᵀ T) :
    Matrix (T × S) ((T × S) × (T × S)) ℂ :=
  Matrix.of fun out uv =>
    if out = (uv.1.1,uv.2.2) then
      ((doubleFineFourCycle C D).map (starRingEnd ℂ)) out (uv.1.2,uv.2.1)
    else 0

/-- Through the checked occupied chart the native host product
reads the normalized fine product, with its exact scale. -/
theorem fineHostMultiplication_transport
    (F : MaskedDoubleHadamardForm C) (G : MaskedDoubleHadamardForm D)
    (hadamard : H.IsHadamard) :
    let J := projectionProductChart (fineHostRoot S T) (fineColumnCorner D) (fineRowCorner C)
    vecMatrixProduct * (J ⊗ₖ J) = fineHostRoot S T • (J * fineHostMultiplication C D) := by
  intro J
  ext x ⟨u,v⟩
  let X := fineHostBasis C D u
  let Y := fineHostBasis C D v
  let Z := fineHostBasis C D (u.1,v.2)
  let W := ((doubleFineFourCycle C D).map (starRingEnd ℂ)) (u.1,v.2) (u.2,v.1)
  let s := fineHostRoot S T
  have exactProduct : X * Y = (s * W) • Z := by
    have product : s⁻¹ • (X * Y) = W • Z := fineHostBasis_product F G hadamard u v
    by_cases nonzero : s = 0
    · simp [X, fineHostBasis, ← show s = fineHostRoot S T from rfl, nonzero]
    · have paid := congrArg (s • ·) product
      simpa only [smul_smul, mul_inv_cancel₀ nonzero, one_smul] using paid
  have vectorProduct := congrFun (vecMatrixProduct_mulVec X Y) x
  have left : (vecMatrixProduct * (J ⊗ₖ J) : Matrix (Fin q × Fin q) ((T × S) × (T × S)) ℂ) x (u,v) = (X * Y).vec x := by
    change (∑ z : (Fin q × Fin q) × (Fin q × Fin q),
      vecMatrixProduct x z * (X.vec z.1 * Y.vec z.2)) = _
    exact vectorProduct
  rw [left,exactProduct]
  change (s * W) * Z.vec x = s * ∑ a : T × S, J x a * fineHostMultiplication C D a (u,v)
  have coefficient (a : T × S) :
      J x a * fineHostMultiplication C D a (u,v) =
        if a = (u.1,v.2) then J x a * W else 0 := by
    by_cases same : a = (u.1,v.2)
    · subst a
      simp [fineHostMultiplication,W]
    · simp [fineHostMultiplication,same]
  simp only [coefficient, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  change s * W * Z.vec x = s * (Z.vec x * W)
  ring

end SymPlGH.TwoSorted
