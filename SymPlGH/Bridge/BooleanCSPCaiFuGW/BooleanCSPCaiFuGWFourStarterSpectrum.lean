module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWKowalczykDegreeFourSpectrum
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWRecursiveActualTransfer
public import SymPlGH.Bridge.PresentationComplexEmbedding

/-!
# Original-field conditions for the first degree-four starter

The physical transition has the source's (M_{1,3}) matrix after
embedding. Its complex spectrum supplies the two predicates needed
by the exact, original-field interpolation code.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Matrix

noncomputable section

variable {K : Type} [Field K]

/-- If a `2 × 2` matrix becomes nonsingular with eigenvalues of unequal norm after a complex
    embedding, it is invertible and none of its positive powers is a scalar matrix. -/
theorem BinaryComplexNonsingularUnequalNormSpectrum.original_field
    (embedding : K →+* ℂ) (M : Matrix (Fin 2) (Fin 2) K)
    (spectral : BinaryComplexNonsingularUnequalNormSpectrum (embedding.mapMatrix M)) :
    IsUnit M ∧ ∀ k : ℕ, 0 < k → ∀ c : K, M ^ k ≠ c • (1 : Matrix (Fin 2) (Fin 2) K) := by
  refine ⟨(Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr ?_), ?_⟩
  · intro zero
    exact spectral.1 (by rw [← embedding.map_det M, zero, map_zero])
  · intro k positive c equal
    apply spectral.no_scalar_positive_power _ k positive (embedding c)
    have mapped := congrArg embedding.mapMatrix equal
    rw [map_pow] at mapped
    refine mapped.trans ?_
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, map_mul]
    split <;> simp

/-- The Guo–Williams generator matrix is symmetric. -/
theorem guoWilliamsGenerator_isSymm (a b : K) : (guoWilliamsGenerator a b).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [guoWilliamsGenerator]

/-- The recursive degree-four matrix `B` is symmetric. -/
theorem guoWilliamsFourRecursiveBMatrix_isSymm (a b : K) :
    (guoWilliamsFourRecursiveBMatrix a b).IsSymm := by
  ext i j
  change guoWilliamsGenerator a b j i ^ 3 = guoWilliamsGenerator a b i j ^ 3
  rw [(guoWilliamsGenerator_isSymm a b).apply i j]

/-- The Guo–Williams generator matrix is invertible when `ab ≠ 1`. -/
theorem guoWilliamsGenerator_isUnit (a b : K) (nonRankOne : a * b ≠ 1) :
    IsUnit (guoWilliamsGenerator a b) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply isUnit_iff_ne_zero.mpr
  simpa [Matrix.det_fin_two, guoWilliamsGenerator] using sub_ne_zero.mpr nonRankOne

/-- The complex embedding of the degree-four transition matrix is Kowalczyk's matrix `M13`. -/
theorem guoWilliamsFourTransition_embed (P : Presentation 2) (a b : P.K) :
    (presentationComplexEmbedding P).mapMatrix
      (guoWilliamsGenerator a b * guoWilliamsFourRecursiveBMatrix a b) =
    kowalczykDegreeFourM13 (presentationComplexEmbedding P a) (presentationComplexEmbedding P b) := by
  rw [map_mul]
  unfold kowalczykDegreeFourM13
  congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [RingHom.mapMatrix_apply, guoWilliamsGenerator, guoWilliamsFourRecursiveBMatrix,
      kowalczykDegreeFourBase]

/-- The (M_{1,3}) spectrum supplies the exact original-field orbit
conditions for the paid degree-four right starter. -/
theorem guoWilliamsFourTransition_originalField
    (P : Presentation 2) (a b : P.K)
    (spectral : BinaryComplexNonsingularUnequalNormSpectrum
      (kowalczykDegreeFourM13 (presentationComplexEmbedding P a) (presentationComplexEmbedding P b))) :
    let A := guoWilliamsGenerator a b
    let B := guoWilliamsFourRecursiveBMatrix a b
    IsUnit (A * B) ∧ ∀ k : ℕ, 0 < k → ∀ c : P.K,
      (A * B) ^ k ≠ c • (1 : Matrix (Fin 2) (Fin 2) P.K) := by
  let embedding := presentationComplexEmbedding P
  let M := guoWilliamsGenerator a b * guoWilliamsFourRecursiveBMatrix a b
  have image : BinaryComplexNonsingularUnequalNormSpectrum (embedding.mapMatrix M) := by
    change BinaryComplexNonsingularUnequalNormSpectrum
      ((presentationComplexEmbedding P).mapMatrix
        (guoWilliamsGenerator a b * guoWilliamsFourRecursiveBMatrix a b))
    rw [guoWilliamsFourTransition_embed]
    exact spectral
  exact image.original_field embedding M

end

end SymPlGH.Bridge
