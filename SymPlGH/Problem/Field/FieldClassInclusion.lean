module

public import SymPlGH.Problem.Placed.PlacedFieldClassChart
public import SymPlGH.Problem.Field.FieldClassDecoderCoefficients

/-!
# The isometric field-class inclusion

Each column is the supported phase vector on one field class,
normalized by the positive square root of its width. The charged
Gram is a scalar times the projection onto those columns.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Envelope

open scoped BigOperators Matrix Classical

variable {C I K : Type*} [Fintype C] [Fintype I] [Field K]
  {conj : K →+* K} {V : C → I → K} {mass : ℕ}
  (D : FieldReaderClassChart conj V mass) (embed : K →+* ℂ)

/-- These coefficients are the images of the exact phases and an
inverse positive square root, available in a fixed extension. -/
def fieldClassInclusion : Matrix C (FieldReaderClass V) ℂ :=
  classDecoder (fieldReaderClass V)
    (fun y => (Real.sqrt (D.width : ℝ) : ℂ)⁻¹ * embed (fieldReaderPhase conj V mass y))

private theorem fieldClass_weightNorm
    (phase : ℂ) (unit : phase * star phase = 1) :
    ((Real.sqrt (D.width : ℝ) : ℂ)⁻¹ * phase) *
      star ((Real.sqrt (D.width : ℝ) : ℂ)⁻¹ * phase) = (D.width : ℂ)⁻¹ := by
  let root : ℂ := (Real.sqrt (D.width : ℝ) : ℂ)
  have real : star root = root := Complex.conj_ofReal _
  have square : root * root = (D.width : ℂ) := by
    change ((Real.sqrt (D.width : ℝ) : ℂ) * (Real.sqrt (D.width : ℝ) : ℂ)) = _
    rw [← pow_two,← Complex.ofReal_pow,Real.sq_sqrt (Nat.cast_nonneg _),Complex.ofReal_natCast]
  change (root⁻¹ * phase) * star (root⁻¹ * phase) = _
  rw [star_mul,star_inv₀,real]
  calc
    _ = (root * root)⁻¹ * (phase * star phase) := by rw [← pow_two root, ← inv_pow, pow_two]; ring
    _ = _ := by rw [square,unit,mul_one]

/-- Different columns are disjoint, and each actual class has the
common width required for unit norm. -/
theorem fieldClassInclusion_weights_isometry
    (phase : C → ℂ) (unit : ∀ y, phase y * star (phase y) = 1) :
    let B := classDecoder (fieldReaderClass V) (fun y => (Real.sqrt (D.width : ℝ) : ℂ)⁻¹ * phase y)
    Bᴴ * B = 1 := by
  let B := classDecoder (fieldReaderClass V) (fun y => (Real.sqrt (D.width : ℝ) : ℂ)⁻¹ * phase y)
  change Bᴴ * B = 1
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases eq : a = b
  · subst b
    rw [ite_eq_left rfl]
    have term (y : C) : Bᴴ a y * B y a =
        if fieldReaderClass V y = a then (D.width : ℂ)⁻¹ else 0 := by
      simp only [Matrix.conjTranspose_apply,B,classDecoder]
      split_ifs with h
      · rw [mul_comm,fieldClass_weightNorm D (phase y) (unit y)]
      · simp
    simp_rw [term]
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    let y := fieldReaderRepresentative V a
    have same : fieldReaderClass V y = a := fieldReaderClass_representative V a
    rw [← same]
    change (fieldReaderClassSize V y : ℂ) * (D.width : ℂ)⁻¹ = 1
    rw [D.size y,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr D.width_pos.ne')]
  · rw [ite_eq_right eq]
    apply Finset.sum_eq_zero
    intro y _
    simp only [Matrix.conjTranspose_apply,B,classDecoder]
    by_cases same : fieldReaderClass V y = a
    · have other : fieldReaderClass V y ≠ b := fun h => eq (same.symm.trans h)
      simp [other]
    · simp [same]


/-- The actual reader phase gives the normalized class inclusion. -/
theorem fieldClassInclusion_isometry
    (compatible : ∀ x, embed (conj x) = star (embed x)) :
    (fieldClassInclusion D embed)ᴴ * fieldClassInclusion D embed = 1 := by
  apply fieldClassInclusion_weights_isometry D
  intro y
  have read := congrArg embed (D.unit y)
  simpa only [map_mul,compatible,map_one] using read

omit [Fintype C] in
/-- Multiplying back by the width leaves just the support and phase
of the occupied projection. -/
theorem normalizedClassDecoder_width_smul_gram {A : Type*} [Fintype A] [DecidableEq A]
    (classOf : C → A) (phase : C → ℂ) (width : ℕ) (positive : 0 < width)
    (y z : C) :
    let B := classDecoder classOf (fun x => (Real.sqrt (width : ℝ) : ℂ)⁻¹ * phase x)
    ((width : ℂ) • (B * Bᴴ)) y z =
      if classOf y = classOf z then phase y * star (phase z) else 0 := by
  dsimp only
  rw [Matrix.smul_apply,smul_eq_mul,classDecoder_gram_apply]
  by_cases same : classOf y = classOf z
  · rw [ite_eq_left same,ite_eq_left same,star_mul,star_inv₀]
    let root : ℂ := (Real.sqrt (width : ℝ) : ℂ)
    have real : star root = root := Complex.conj_ofReal _
    have square : root * root = (width : ℂ) := by
      change ((Real.sqrt (width : ℝ) : ℂ) * (Real.sqrt (width : ℝ) : ℂ)) = _
      rw [← pow_two,← Complex.ofReal_pow,Real.sq_sqrt (Nat.cast_nonneg _),Complex.ofReal_natCast]
    have live : root ≠ 0 := by
      intro zero
      rw [zero,zero_mul] at square
      exact (Nat.cast_ne_zero.mpr positive.ne') square.symm
    change (width : ℂ) * (root⁻¹ * phase y * (star (phase z) * (star root)⁻¹)) = _
    rw [real,← square]
    field_simp
  · rw [ite_eq_right same,ite_eq_right same,mul_zero]

variable [Fintype (FieldReaderClass V)]

/-- Reading the charged Gram and normalizing its known scalar gives
the occupied projection on the precise field-class range. -/
theorem fieldReaderGram_eq_classInclusion_projector
    (compatible : ∀ x, embed (conj x) = star (embed x)) :
    (fieldReaderGramMatrix conj V).map embed =
      ((mass : ℂ) * (D.width : ℂ)) •
        (fieldClassInclusion D embed * (fieldClassInclusion D embed)ᴴ) := by
  rw [← smul_smul]
  ext y z
  rw [Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,fieldClassInclusion,
    normalizedClassDecoder_width_smul_gram (fieldReaderClass V)
      (fun y => embed (fieldReaderPhase conj V mass y)) D.width D.width_pos]
  change embed (fieldReaderGram conj V y z) = _
  rw [D.gram y z]
  by_cases same : fieldReaderClass V y = fieldReaderClass V z
  · simp only [ite_eq_left same,map_mul,map_natCast,compatible]
    ring
  · rw [ite_eq_right same,ite_eq_right same,map_zero,mul_zero]

end SymPlGH.Envelope
