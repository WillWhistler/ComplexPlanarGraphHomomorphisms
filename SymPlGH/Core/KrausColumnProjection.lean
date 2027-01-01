module

public import SymPlGH.Core.RotatedGramChannel

/-!
# Projection onto the occupied Kraus columns

A positive Gram proportional to a projection has precisely the
column space of its factor as the fixed space of the projection.
For a real Choi cut the un-conjugated Kraus entries give the
same Gram.
-/

@[expose] public section

namespace SymPlGH

open scoped Matrix ComplexOrder

variable {I J Z : Type*} [Fintype I] [Fintype J] [Fintype Z]

omit [Fintype Z] in
/-- If `F F* = c Q` with `Q` a projection and `c ≠ 0`, a vector is fixed by `Q` exactly when it
    lies in the column span of `F`. -/
theorem fixed_of_factorGram_iff_mulVec (F : Matrix I J ℂ) (Q : Matrix I I ℂ)
    (projection : IsIdempotentElem Q) (c : ℂ) (live : c ≠ 0)
    (gram : F*Fᴴ = c • Q) (v : I → ℂ) :
    Q *ᵥ v = v ↔ ∃ coeff : J → ℂ, v = F *ᵥ coeff := by
  constructor
  · intro fixed
    refine ⟨c⁻¹ • (Fᴴ *ᵥ v),?_⟩
    rw [Matrix.mulVec_smul,Matrix.mulVec_mulVec,gram,Matrix.smul_mulVec,smul_smul,
      inv_mul_cancel₀ live,one_smul,fixed]
  · rintro ⟨coeff,rfl⟩
    let _ : DecidableEq I := Classical.decEq I
    have zero : (1-Q) * (F*Fᴴ) = 0 := by
      rw [gram,Matrix.mul_smul,Matrix.sub_mul,Matrix.one_mul,projection.eq,sub_self,smul_zero]
    have supported := (Matrix.mul_self_mul_conjTranspose_eq_zero F (1-Q)).mp zero
    rw [Matrix.sub_mul,Matrix.one_mul,sub_eq_zero] at supported
    rw [Matrix.mulVec_mulVec,← supported]

omit [Fintype I] [Fintype J] [Fintype Z] in
/-- Vectorize each Kraus matrix in the physical matrix-entry
order. -/
def krausColumnFactor (U : Matrix (I×I) Z ℂ) : Matrix (I×I) Z ℂ :=
  U.submatrix Prod.swap id

omit [Fintype I] [Fintype J] in
/-- The Kraus column factor applied to `c` gives the entries of `∑ z, c z • adjacentKraus U z`. -/
theorem krausColumnFactor_mulVec (U : Matrix (I×I) Z ℂ) (c : Z → ℂ) :
    krausColumnFactor U *ᵥ c = ChannelProjection.entries (∑ z, c z • adjacentKraus U z) := by
  funext ⟨i,j⟩
  simp only [krausColumnFactor,adjacentKraus,ChannelProjection.entries,
    Matrix.mulVec,dotProduct,Matrix.submatrix_apply,Prod.swap_prod_mk,id_eq,Matrix.of_apply,
    Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,mul_comm]

end SymPlGH
