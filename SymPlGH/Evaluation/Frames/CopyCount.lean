module

public import SymPlGH.Evaluation.Frames.CodeOpeningCoordinates
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The size of a copy basis of the code

See Lemma 13.19 and Theorem 13.16. A copy basis of the code `K` is an
orthonormal basis of the points fixed by `P_K`. When `P_K = U U*` for an isometry `U` with columns
indexed by `A`, the fixed points are the range of `U`, so every copy basis has `|A|` elements
(`CopyCoordinates.k_eq_of_isometry`). For the code of the atoms, `U` is the matrix of the normalized
atoms, so the copy basis has as many points as atoms.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Frames.CodeOpeningCoordinates

open Matrix SymPlGH.CopyPartition SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Structural

variable {F : Alphabet Unit} {T : Passage F} {Kin : CodeOpeningInput T}

local notation "X" => Index F.dim pair

/-- The points fixed by `U U*` are the range of an isometry `U`. -/
def fixedPointsEquiv {A : Type} [Fintype A] [DecidableEq A] (U : Matrix X A ℂ) (hU : Uᴴ * U = 1) :
    frobeniusSupportedPoints (U * Uᴴ) ≃ₗ[ℂ] Matrix A Unit ℂ where
  toFun v := Uᴴ * v.1
  invFun w := ⟨U * w, by
    change U * Uᴴ * (U * w) = U * w
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU, Matrix.one_mul]⟩
  map_add' v w := Matrix.mul_add _ _ _
  map_smul' c v := Matrix.mul_smul _ _ _
  left_inv v := by
    apply Subtype.ext
    change U * (Uᴴ * v.1) = v.1
    rw [← Matrix.mul_assoc]
    exact v.2
  right_inv w := by
    change Uᴴ * (U * w) = w
    rw [← Matrix.mul_assoc, hU, Matrix.one_mul]

namespace CopyCoordinates

variable (B : CopyCoordinates Kin)

/-- The vectors of a copy basis are linearly independent. -/
theorem linearIndependent : LinearIndependent ℂ B.e := by
  rw [Fintype.linearIndependent_iff]
  intro g hg b
  have h := congrArg (fun v => ((B.e b)ᴴ * v) () ()) hg
  simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.sum_apply, Matrix.smul_apply, B.orth,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Matrix.mul_zero, Matrix.zero_apply] at h
  exact h

/-- **The size of a copy basis** is the rank of the code: if `P_K = U U*` for an isometry `U`
with columns indexed by `A`, every copy basis has `|A|` points. -/
theorem k_eq_of_isometry {A : Type} [Fintype A] [DecidableEq A] (U : Matrix X A ℂ) (hU : Uᴴ * U = 1)
    (hcode : Kin.code = U * Uᴴ) : B.k = Fintype.card A := by
  have h1 : Module.finrank ℂ (Submodule.span ℂ (Set.range B.e)) = B.k := by
    rw [finrank_span_eq_card B.linearIndependent, Fintype.card_fin]
  rw [← h1, B.span, hcode, (fixedPointsEquiv U hU).finrank_eq, Module.finrank_matrix,
    Fintype.card_unit, mul_one, Module.finrank_self, mul_one]

end CopyCoordinates

end SymPlGH.Evaluation.Frames.CodeOpeningCoordinates
