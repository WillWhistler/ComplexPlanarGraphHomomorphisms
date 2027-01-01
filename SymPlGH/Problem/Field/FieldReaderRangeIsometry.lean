module

public import SymPlGH.Problem.Field.FieldClassInclusion

/-!
# The isometry onto the field current range

The class coordinate maps into the left matrix host by the
conjugate representative current. Its normalization uses the
common squared field norm. The unnormalized placed reader
factors through the two isometric inclusions.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Envelope

open scoped Matrix Classical BigOperators

variable {C I K : Type*} [Fintype C] [Fintype I] [Field K]
  {conj : K →+* K} {V : C → I → K} {mass : ℕ}
  (D : FieldReaderClassChart conj V mass) (embed : K →+* ℂ)

/-- The flat physical matrix of the conjugate reader, before class
compression. Its domain still has all physical controls. -/
def conjugatedFieldMatrix (embed : K →+* ℂ) (V : C → I → K) : Matrix I C ℂ :=
  Matrix.of fun p y => star (embed (V y p))

/-- The class basis in its actual matrix host. -/
def fieldRangeInclusion (embed : K →+* ℂ) (V : C → I → K) (mass : ℕ) :
    Matrix I (FieldReaderClass V) ℂ :=
  (Real.sqrt (mass : ℝ) : ℂ)⁻¹ •
    Matrix.of fun p a => star (embed (V (fieldReaderRepresentative V a) p))

include D in
private theorem representative_gram
    (a b : FieldReaderClass V) :
    fieldReaderGram conj V (fieldReaderRepresentative V a) (fieldReaderRepresentative V b) =
      if a = b then (mass : K) else 0 := by
  simp only [D.gram,fieldReaderClass_representative]
  by_cases same : a = b
  · subst b
    rw [ite_eq_left rfl,mul_assoc,D.unit,mul_one]
    simp
  · simp only [ite_eq_right same]

include D in
/-- The normalized representatives are orthonormal in the matrix
host, with the usual Hilbert–Schmidt coordinate product. -/
theorem fieldRangeInclusion_isometry (positive : 0 < mass)
    (compatible : ∀ x, embed (conj x) = star (embed x)) :
    (fieldRangeInclusion embed V mass)ᴴ * fieldRangeInclusion embed V mass = 1 := by
  let M : Matrix I (FieldReaderClass V) ℂ :=
    Matrix.of fun p a => star (embed (V (fieldReaderRepresentative V a) p))
  let root : ℂ := ↑(Real.sqrt (mass : ℝ))
  have real : star root = root := Complex.conj_ofReal _
  have square : root ^ 2 = (mass : ℂ) := by
    change ((Real.sqrt (mass : ℝ) : ℂ) ^ 2) = _
    rw [← Complex.ofReal_pow,Real.sq_sqrt (Nat.cast_nonneg _),Complex.ofReal_natCast]
  have unscaled : Mᴴ * M = (mass : ℂ) • (1 : Matrix (FieldReaderClass V) (FieldReaderClass V) ℂ) := by
    ext a b
    rw [Matrix.mul_apply]
    simp only [M,Matrix.conjTranspose_apply,Matrix.of_apply,star_star]
    rw [← fieldReaderGram_embed embed conj compatible,representative_gram D,
      Matrix.smul_apply,smul_eq_mul]
    by_cases same : a = b
    · subst b
      simp
    · simp [same]
  change (root⁻¹ • M)ᴴ * (root⁻¹ • M) = _
  rw [Matrix.conjTranspose_smul,star_inv₀,real,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    unscaled,smul_smul,← pow_two root⁻¹,inv_pow,square,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr positive.ne'),one_smul]

private theorem root_ne_zero {n : ℕ} (positive : 0 < n) : (Real.sqrt (n : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.2 (Nat.cast_pos.mpr positive)).ne'

variable [Fintype (FieldReaderClass V)]

/-- The literal reader restricts to the isometry after dividing by
the two positive normalizing roots. It annihilates the complement
of the occupied field range. -/
theorem conjugatedFieldMatrix_factor (positive : 0 < mass) :
    conjugatedFieldMatrix embed V =
      ((Real.sqrt (mass : ℝ) : ℂ) * (Real.sqrt (D.width : ℝ) : ℂ)) •
        (fieldRangeInclusion embed V mass * (fieldClassInclusion D embed)ᴴ) := by
  let root : ℂ := ↑(Real.sqrt (mass : ℝ))
  let widthRoot : ℂ := ↑(Real.sqrt (D.width : ℝ))
  have widthReal : star widthRoot = widthRoot := Complex.conj_ofReal _
  ext p y
  rw [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply]
  let a := fieldReaderClass V y
  rw [Finset.sum_eq_single a]
  · have h := congrArg (fun v : K => star (embed v)) (D.row y p)
    rw [map_mul,star_mul] at h
    change star (embed (V y p)) = _
    rw [h]
    have entry :
        ((fieldClassInclusion D embed)ᴴ) a y =
          star (widthRoot⁻¹ * embed (fieldReaderPhase conj V mass y)) := by
      rw [Matrix.conjTranspose_apply,fieldClassInclusion,classDecoder,ite_eq_left rfl]
    rw [entry,star_mul,star_inv₀,widthReal]
    change _ = (root * widthRoot) * ((root⁻¹ * star
      (embed (V (fieldReaderRepresentative V a) p))) *
      (star (embed (fieldReaderPhase conj V mass y)) * widthRoot⁻¹))
    have live := root_ne_zero positive
    have widthLive := root_ne_zero D.width_pos
    field_simp [root,widthRoot,live,widthLive]
    exact mul_comm _ _
  · intro a' _ different
    rw [Matrix.conjTranspose_apply,fieldClassInclusion,classDecoder,ite_eq_right (Ne.symm different),
      star_zero,mul_zero]
  · simp

/-- The uncompressed return is the occupied host projector times
the product of the common field mass and class width. -/
theorem conjugatedFieldMatrix_rangeGram (positive : 0 < mass)
    (compatible : ∀ x, embed (conj x) = star (embed x)) :
    conjugatedFieldMatrix embed V * (conjugatedFieldMatrix embed V)ᴴ =
      ((mass : ℂ) * (D.width : ℂ)) • (fieldRangeInclusion embed V mass * (fieldRangeInclusion embed V mass)ᴴ) := by
  let scale : ℂ := (Real.sqrt (mass : ℝ) : ℂ) * (Real.sqrt (D.width : ℝ) : ℂ)
  have real : star scale = scale := by
    dsimp only [scale]
    have massReal : star (Real.sqrt (mass : ℝ) : ℂ) = _ := Complex.conj_ofReal _
    have widthReal : star (Real.sqrt (D.width : ℝ) : ℂ) = _ := Complex.conj_ofReal _
    rw [star_mul,massReal,widthReal,mul_comm]
  have square : scale * scale = (mass : ℂ) * (D.width : ℂ) := by
    dsimp only [scale]
    rw [← pow_two,mul_pow,← Complex.ofReal_pow,← Complex.ofReal_pow,
      Real.sq_sqrt (Nat.cast_nonneg _),Real.sq_sqrt (Nat.cast_nonneg _),
      Complex.ofReal_natCast,Complex.ofReal_natCast]
  rw [conjugatedFieldMatrix_factor D embed positive]
  change (scale • (fieldRangeInclusion embed V mass * (fieldClassInclusion D embed)ᴴ)) *
    (scale • (fieldRangeInclusion embed V mass * (fieldClassInclusion D embed)ᴴ))ᴴ = _
  rw [Matrix.conjTranspose_smul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,real,square,Matrix.mul_assoc,
    ← Matrix.mul_assoc ((fieldClassInclusion D embed)ᴴ),fieldClassInclusion_isometry D embed compatible,
    Matrix.one_mul]

end SymPlGH.Envelope
