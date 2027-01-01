module

public import SymPlGH.Core.ComplexNormalizedGram
public import SymPlGH.Core.ProjectiveFrame

/-!
# Exact field classes of a marked reader

A nonzero row determines its class over the coefficient field. The
phase relative to a chosen class representative is an exact Gram
entry divided by the common squared norm.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Envelope

open SymPlGH
open scoped BigOperators Classical

variable {C I K : Type*} [Field K]

/-- The nonzero reader columns are indexed by the physical control colours.
A class is the ray of one such column. -/
abbrev FieldReaderClass (V : C → I → K) :=
  Set.range (fun y => projectiveRay K (V y))

/-- The field class of a colour: the projective ray of its reader vector. -/
def fieldReaderClass (V : C → I → K) (y : C) : FieldReaderClass V :=
  ⟨projectiveRay K (V y), y, rfl⟩

/-- The field reader class map is surjective. -/
theorem fieldReaderClass_surjective (V : C → I → K) :
    Function.Surjective (fieldReaderClass V) := by
  rintro ⟨_, y, rfl⟩
  exact ⟨y,rfl⟩

/-- `FieldReaderClass V` is finite. -/
instance fieldReaderClass_finite [Finite C] (V : C → I → K) : Finite (FieldReaderClass V) :=
  Finite.of_surjective _ (fieldReaderClass_surjective V)

/-- Pick one physical control colour in the given class. -/
def fieldReaderRepresentative (V : C → I → K) (a : FieldReaderClass V) : C :=
  Classical.choose (fieldReaderClass_surjective V a)

/-- The class of the representative of a field reader class is that class. -/
@[simp] theorem fieldReaderClass_representative (V : C → I → K) (a : FieldReaderClass V) :
    fieldReaderClass V (fieldReaderRepresentative V a) = a :=
  Classical.choose_spec (fieldReaderClass_surjective V a)

variable [Fintype I]

/-- The Gram on controls of the conjugated current, in row-entry notation. -/
def fieldReaderGram (conj : K →+* K) (V : C → I → K) (y z : C) : K :=
  ∑ p, V y p * conj (V z p)

/-- The neutral squared-modulus reader Gram. -/
def fieldReaderSquaredGram (conj : K →+* K)
    (V : C → I → K) (mass : ℕ) (y z : C) : K :=
  fieldReaderGram conj V y z * conj (fieldReaderGram conj V y z) / (mass : K) ^ 2

/-- The embedded field reader Gram is the complex Gram of the embedded reader. -/
theorem fieldReaderGram_embed (e : K →+* ℂ) (conj : K →+* K)
    (conjugates : ∀ c, e (conj c) = star (e c))
    (V : C → I → K) (y z : C) :
    e (fieldReaderGram conj V y z) = ∑ p, e (V y p) * star (e (V z p)) := by
  simp only [fieldReaderGram, map_sum, map_mul, conjugates]

/-- If the embedding commutes with conjugation and every vector has squared norm `mass`, each
    diagonal entry of the field reader Gram matrix is `mass`. -/
theorem fieldReaderGram_diagonal (e : K →+* ℂ) (conj : K →+* K)
    (conjugates : ∀ c, e (conj c) = star (e c)) (V : C → I → K) (mass : ℕ)
    (squaredNorm : ∀ y, ∑ p, ‖e (V y p)‖ ^ 2 = (mass : ℝ)) (y : C) :
    fieldReaderGram conj V y y = (mass : K) := by
  apply e.injective
  rw [fieldReaderGram_embed e conj conjugates, map_natCast]
  simp_rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
    ← Complex.ofReal_sum, squaredNorm, Complex.ofReal_natCast]

/-- If the embedding commutes with conjugation and every vector has squared norm `mass`, the
    embedded squared Gram matrix is the normalized complex Gram matrix of the embedded vectors. -/
theorem fieldReaderSquaredGram_embed (e : K →+* ℂ) (conj : K →+* K)
    (conjugates : ∀ c, e (conj c) = star (e c)) (V : C → I → K) (mass : ℕ)
    (squaredNorm : ∀ y, ∑ p, ‖e (V y p)‖ ^ 2 = (mass : ℝ)) (y z : C) :
    e (fieldReaderSquaredGram conj V mass y z) =
      (finiteComplexNormalizedGram (fun y p => e (V y p)) y z : ℂ) := by
  rw [fieldReaderSquaredGram, map_div₀, map_mul, conjugates, map_pow, map_natCast,
    fieldReaderGram_embed e conj conjugates, Complex.star_def, Complex.mul_conj']
  rw [finiteComplexNormalizedGram_formula, squaredNorm y, squaredNorm z]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast,
    starRingEnd_apply, pow_two]

/-- The class phase is read directly from the original field. -/
def fieldReaderPhase (conj : K →+* K) (V : C → I → K) (mass : ℕ) (y : C) : K :=
  fieldReaderGram conj V y (fieldReaderRepresentative V (fieldReaderClass V y)) / (mass : K)

variable [CharZero K]

/-- When every diagonal field reader Gram entry is `mass`, each reader `V y` is its phase times the
    reader of its class representative. -/
theorem fieldReaderPhase_read (conj : K →+* K) (V : C → I → K) (mass : ℕ)
    (positive : 0 < mass) (diagonal : ∀ y, fieldReaderGram conj V y y = (mass : K))
    (y : C) (p : I) :
    V y p = fieldReaderPhase conj V mass y *
      V (fieldReaderRepresentative V (fieldReaderClass V y)) p := by
  let base := fieldReaderRepresentative V (fieldReaderClass V y)
  have same : projectiveRay K (V base) = projectiveRay K (V y) :=
    congrArg Subtype.val (fieldReaderClass_representative V (fieldReaderClass V y))
  obtain ⟨a, proportional⟩ := (projectiveRay_eq_iff K _ _).mp same
  have read (j : I) : V y j = (a : K) * V base j := (congrFun proportional j).symm
  have scalar :
      fieldReaderGram conj V y base = (a : K) * (mass : K) := by
    rw [← diagonal base]
    simp only [fieldReaderGram, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [read j, mul_assoc]
  have phase : fieldReaderPhase conj V mass y = (a : K) := by
    change fieldReaderGram conj V y base / (mass : K) = _
    rw [scalar, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr positive.ne')]
  rw [phase]
  exact read p

/-- A reader phase times its conjugate is one. -/
theorem fieldReaderPhase_mul_conj (conj : K →+* K) (V : C → I → K) (mass : ℕ)
    (positive : 0 < mass) (diagonal : ∀ y, fieldReaderGram conj V y y = (mass : K))
    (y : C) :
    fieldReaderPhase conj V mass y * conj (fieldReaderPhase conj V mass y) = 1 := by
  let base := fieldReaderRepresentative V (fieldReaderClass V y)
  let t := fieldReaderPhase conj V mass y
  apply mul_right_cancel₀ (Nat.cast_ne_zero.mpr positive.ne' : (mass : K) ≠ 0)
  change (t * conj t) * (mass : K) = 1 * (mass : K)
  rw [one_mul]
  calc
    _ = (t * conj t) * fieldReaderGram conj V base base := by rw [diagonal base]
    _ = fieldReaderGram conj V y y := by
      simp only [fieldReaderGram, Finset.mul_sum, fieldReaderPhase_read conj V mass positive diagonal y,
        map_mul]
      apply Finset.sum_congr rfl
      intro p _
      change t * conj t * (V base p * conj (V base p)) = _
      ring
    _ = _ := diagonal y

omit [CharZero K] in
/-- Two points with squared Gram value one have the same field reader class. -/
theorem fieldReaderClass_eq_of_squaredGram_eq_one (e : K →+* ℂ) (conj : K →+* K)
    (conjugates : ∀ c, e (conj c) = star (e c)) (V : C → I → K) (mass : ℕ)
    (positive : 0 < mass) (squaredNorm : ∀ y, ∑ p, ‖e (V y p)‖ ^ 2 = (mass : ℝ))
    {y z : C} (one : fieldReaderSquaredGram conj V mass y z = 1) :
    fieldReaderClass V y = fieldReaderClass V z := by
  have live (x : C) : ∃ p, V x p ≠ 0 := by
    by_contra! hz
    have contrad := squaredNorm x
    simp only [hz, map_zero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
      Finset.sum_const_zero] at contrad
    exact positive.ne' (by exact_mod_cast contrad.symm)
  obtain ⟨p, hp⟩ := live y
  have normalized : finiteComplexNormalizedGram (fun y p => e (V y p)) y z = 1 := by
    apply Complex.ofReal_injective
    rw [← fieldReaderSquaredGram_embed e conj conjugates V mass squaredNorm, one, map_one]
    norm_cast
  have embeddedLive (x : C) : ∃ p, e (V x p) ≠ 0 := by
    obtain ⟨j, hj⟩ := live x
    exact ⟨j, (map_ne_zero e).mpr hj⟩
  obtain ⟨a, ha, proportional⟩ := (finiteComplexNormalizedGram_eq_one_iff
    (fun y p => e (V y p)) y z (embeddedLive y) (embeddedLive z)).mp normalized
  let c := V z p / V y p
  have image : e c = a := by
    change e (V z p / V y p) = _
    rw [map_div₀, proportional p, mul_div_cancel_right₀ _ ((map_ne_zero e).mpr hp)]
  have hc : c ≠ 0 := by
    intro hz
    exact ha (image.symm.trans (by simp [hz]))
  apply Subtype.ext
  apply (projectiveRay_eq_iff K _ _).mpr
  refine ⟨Units.mk0 c hc, funext fun j => e.injective ?_⟩
  change e (c * V y j) = _
  rw [map_mul, image, proportional]

/-- After finite-ray calibration, the conjugate-reader Gram is the
rank-one outer product of its class phases on each class. -/
theorem fieldReaderGram_class_eq (e : K →+* ℂ) (conj : K →+* K)
    (conjugates : ∀ c, e (conj c) = star (e c)) (V : C → I → K) (mass : ℕ)
    (positive : 0 < mass) (squaredNorm : ∀ y, ∑ p, ‖e (V y p)‖ ^ 2 = (mass : ℝ))
    (split : ∀ y z, fieldReaderSquaredGram conj V mass y z = 0 ∨
      fieldReaderSquaredGram conj V mass y z = 1) (y z : C) :
    fieldReaderGram conj V y z =
      if fieldReaderClass V y = fieldReaderClass V z then
        (mass : K) * fieldReaderPhase conj V mass y * conj (fieldReaderPhase conj V mass z)
      else 0 := by
  have diagonal := fieldReaderGram_diagonal e conj conjugates V mass squaredNorm
  by_cases same : fieldReaderClass V y = fieldReaderClass V z
  · rw [ite_eq_left same]
    unfold fieldReaderGram at ⊢
    have readY := fieldReaderPhase_read conj V mass positive diagonal y
    have readZ := fieldReaderPhase_read conj V mass positive diagonal z
    simp_rw [readY, readZ, ← same, map_mul]
    rw [show (mass : K) = fieldReaderGram conj V (fieldReaderRepresentative V (fieldReaderClass V y))
      (fieldReaderRepresentative V (fieldReaderClass V y)) from (diagonal _).symm]
    simp only [fieldReaderGram, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    ring
  · rw [ite_eq_right same]
    rcases split y z with h | h
    · have hz := (div_eq_zero_iff.mp h).resolve_right (pow_ne_zero _ (Nat.cast_ne_zero.mpr positive.ne'))
      rcases mul_eq_zero.mp hz with hz | hz
      · exact hz
      · exact conj.injective (hz.trans (map_zero conj).symm)
    · exact False.elim (same (fieldReaderClass_eq_of_squaredGram_eq_one e conj conjugates V mass
        positive squaredNorm h))

end SymPlGH.Envelope
