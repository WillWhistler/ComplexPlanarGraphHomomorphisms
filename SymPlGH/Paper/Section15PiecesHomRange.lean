module

public import SymPlGH.Paper.Section15PiecesHomBlocks

/-!
# Range of the projection onto right module maps

A right-linear block is determined by its value on the unit. Extending the
blocks from these values fixes every right-linear matrix. Cutting on the two
sides then gives the maps from the range of `G` to the range of `E`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsBimoduleMaps
open scoped Kronecker Matrix

variable {Λ Y : Type} [Fintype Λ] [DecidableEq Λ] [Fintype Y] [DecidableEq Y]

/-- The composite of two right-linear maps is right-linear. -/
theorem RightLinearBlocks.mul {A : RegAlgebra Λ ℂ} {T S : Matrix (Y × Λ) (Y × Λ) ℂ}
    (h : RightLinearBlocks A T) (h' : RightLinearBlocks A S) : RightLinearBlocks A (T * S) := by
  intro z
  rw [Matrix.mul_assoc, h', ← Matrix.mul_assoc, h, Matrix.mul_assoc]

private def homBlock (T : Matrix (Y × Λ) (Y × Λ) ℂ) (i j : Y) : Matrix Λ Λ ℂ :=
  Matrix.of fun a b => T (i, a) (j, b)

private theorem rightLinearBlocks_iff (A : RegAlgebra Λ ℂ) (T : Matrix (Y × Λ) (Y × Λ) ℂ) :
    RightLinearBlocks A T ↔
      ∀ i j z, homBlock T i j * rightMulR A z = rightMulR A z * homBlock T i j := by
  have entry (i j : Y) (a b : Λ) (z : Λ → ℂ) :
      (T * ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulR A z)) (i, a) (j, b) =
        (((1 : Matrix Y Y ℂ) ⊗ₖ rightMulR A z) * T) (i, a) (j, b) ↔
      (homBlock T i j * rightMulR A z) a b = (rightMulR A z * homBlock T i j) a b := by
    simp [homBlock, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply,
      Matrix.kroneckerMap_apply, ite_mul, mul_ite]
  constructor
  · intro h i j z
    ext a b
    exact (entry i j a b z).mp (congrFun (congrFun (h z) (i, a)) (j, b))
  · intro h z
    ext ⟨i, a⟩ ⟨j, b⟩
    exact (entry i j a b z).mpr (congrFun (congrFun (h i j z) a) b)

private theorem extendBlocks_rightLinear (A : RegAlgebra Λ ℂ) (hA : A.Assoc)
    (T : Matrix (Y × Λ) (Y × Λ) ℂ) : RightLinearBlocks A (extendBlocks A T) := by
  apply (rightLinearBlocks_iff A _).mpr
  intro i j z
  exact leftMulR_mul_rightMulR A hA (homBlock T i j *ᵥ A.unit) z

omit [Fintype Y] [DecidableEq Y] in
private theorem homBlock_ext (A : RegAlgebra Λ ℂ) (M N : Matrix Λ Λ ℂ)
    (hM : ∀ z, M * rightMulR A z = rightMulR A z * M)
    (hN : ∀ z, N * rightMulR A z = rightMulR A z * N) (hu : M *ᵥ A.unit = N *ᵥ A.unit) :
    M = N := by
  apply eq_of_mulVec_single
  intro b
  have e : rightMulR A (Pi.single b 1) *ᵥ A.unit = Pi.single b 1 := by
    rw [rightMulR_mulVec_eq, leftMulR_unit', Matrix.one_mulVec]
  rw [← e, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hM, hN, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, hu]

private theorem extendBlocks_fixed (A : RegAlgebra Λ ℂ) (hA : A.Assoc)
    (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a, b) = if i = a then 1 else 0)
    (T : Matrix (Y × Λ) (Y × Λ) ℂ) (h : RightLinearBlocks A T) : extendBlocks A T = T := by
  ext ⟨i, a⟩ ⟨j, b⟩
  have e := homBlock_ext A (homBlock (extendBlocks A T) i j) (homBlock T i j)
    ((rightLinearBlocks_iff A _).mp (extendBlocks_rightLinear A hA T) i j)
    ((rightLinearBlocks_iff A _).mp h i j)
    (leftMulR_mulVec_unit A hmu (homBlock T i j *ᵥ A.unit))
  exact congrFun (congrFun e a) b

/-- For right-linear idempotents `G` and `E`, the block extension followed by
the cuts is idempotent with range the right module maps from `G` to `E`. -/
theorem rightHomProj_range (A : RegAlgebra Λ ℂ) (hA : A.Assoc)
    (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a, b) = if i = a then 1 else 0)
    (G E : Matrix (Y × Λ) (Y × Λ) ℂ) (hG : G * G = G) (hE : E * E = E)
    (hgc : RightLinearBlocks A G) (hec : RightLinearBlocks A E) :
    IsIdempotentElem (rightHomProj A G E) ∧
      (∀ T, T ∈ LinearMap.range (rightHomProj A G E) ↔
        RightLinearBlocks A T ∧ E * T = T ∧ T * G = T) := by
  let P := rightHomProj A G E
  let C (T : Matrix (Y × Λ) (Y × Λ) ℂ) := RightLinearBlocks A T ∧ E * T = T ∧ T * G = T
  have image (T) : C (P T) := by
    unfold P C
    rw [rightHomProj_apply]
    refine ⟨(hec.mul (extendBlocks_rightLinear A hA T)).mul hgc, ?_, ?_⟩
    · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hE]
    · rw [Matrix.mul_assoc _ G G, hG]
  have fixed (T) (h : C T) : P T = T := by
    unfold P
    rw [rightHomProj_apply, extendBlocks_fixed A hA hmu T h.1, h.2.1, h.2.2]
  constructor
  · change P * P = P
    exact LinearMap.ext fun T => fixed (P T) (image T)
  · intro T
    constructor
    · rintro ⟨S, rfl⟩
      exact image S
    · exact fun h => ⟨T, fixed T h⟩

end SymPlGH.Paper.Section15Steps
