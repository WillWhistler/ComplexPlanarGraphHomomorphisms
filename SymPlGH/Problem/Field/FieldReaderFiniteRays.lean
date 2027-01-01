module

public import SymPlGH.Problem.Field.FieldReaderClasses
public import SymPlGH.Core.Finite.FinitePowerTableCalibration
public import SymPlGH.Core.DiagonalScalarConeConstantModulus
public import Mathlib.Data.Matrix.Mul

/-!
# Field-class widths from finite rays

The neutral squared-modulus Gram is calibrated by pointwise powers.
The charged Gram has one positive scalar on each phase line, so its
ordinary powers calibrate the fibre sizes.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Envelope

open SymPlGH
open scoped Matrix BigOperators Classical

variable {C I K : Type*} [Fintype I] [Field K] [CharZero K]

/-- A finite frame of actual pointwise powers forces the normalized
squared-modulus Gram to be a zero-one table. -/
theorem fieldReaderSquaredGram_zero_or_one_of_finite_powers
    (e : K →+* ℂ) (conj : K →+* K) (conjugates : ∀ c, e (conj c) = star (e c))
    (V : C → I → K) (mass : ℕ) (positive : 0 < mass)
    (squaredNorm : ∀ y, ∑ p, ‖e (V y p)‖ ^ 2 = (mass : ℝ))
    (finite : (projectiveRay K '' Set.range (fun k : ℕ => fun p : C × C =>
      fieldReaderSquaredGram conj V mass p.1 p.2 ^ (k+1))).Finite) (y z : C) :
    fieldReaderSquaredGram conj V mass y z = 0 ∨
      fieldReaderSquaredGram conj V mass y z = 1 := by
  let G (p : C × C) := fieldReaderSquaredGram conj V mass p.1 p.2
  have nonzero : (mass : K) ≠ 0 := Nat.cast_ne_zero.mpr positive.ne'
  have diag : G (y,y) = 1 := by
    unfold G fieldReaderSquaredGram
    rw [fieldReaderGram_diagonal e conj conjugates V mass squaredNorm y,
      map_natCast, pow_two, div_self (mul_ne_zero nonzero nonzero)]
  by_cases hz : G (y,z) = 0
  · exact Or.inl hz
  right
  have ratio := finite_power_tables_nonzero_entry_ratio_has_finite_order
    (Set.range (fun k : ℕ => fun p => G p ^ (k+1))) finite
    G id 1 Nat.one_pos (fun k p => G p ^ (k+1)) (fun k => ⟨k,rfl⟩)
    (fun k p => by rw [mul_one]; rfl) hz (diag.symm ▸ one_ne_zero)
  have norm := embedded_norm_eq_of_ratio_finiteOrder e (G (y,z)) (G (y,y))
    (by rw [diag, map_one]; exact one_ne_zero) (isOfFinOrder_iff_pow_eq_one.mpr ratio)
  rw [diag, map_one, norm_one] at norm
  have image := fieldReaderSquaredGram_embed e conj conjugates V mass squaredNorm y z
  change e (G (y,z)) = _ at image
  rw [image, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (finiteComplexNormalizedGram_nonneg _ _ _)] at norm
  apply e.injective
  rw [image, norm, Complex.ofReal_one, map_one]

variable [Fintype C]

/-- The number of physical colours in the class of a control. -/
def fieldReaderClassSize (V : C → I → K) (y : C) : ℕ :=
  (Finset.univ.filter (fun z => fieldReaderClass V z = fieldReaderClass V y)).card

omit [Fintype I] [CharZero K] in
/-- The field reader class size is positive. -/
theorem fieldReaderClassSize_pos (V : C → I → K) (y : C) :
    0 < fieldReaderClassSize V y :=
  Finset.card_pos.mpr ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩

/-- Regard the control Gram as a square matrix acting on the physical
right shore. -/
def fieldReaderGramMatrix (conj : K →+* K) (V : C → I → K) : Matrix C C K :=
  Matrix.of (fieldReaderGram conj V)

variable [DecidableEq C]

omit [CharZero K] [DecidableEq C] in
private theorem fieldReaderGramMatrix_square
    (conj : K →+* K) (V : C → I → K) (mass : ℕ)
    (gram : ∀ y z, fieldReaderGram conj V y z =
      if fieldReaderClass V y = fieldReaderClass V z then
        (mass : K) * fieldReaderPhase conj V mass y * conj (fieldReaderPhase conj V mass z)
      else 0)
    (unit : ∀ y, fieldReaderPhase conj V mass y * conj (fieldReaderPhase conj V mass y) = 1)
    (y z : C) :
    (fieldReaderGramMatrix conj V * fieldReaderGramMatrix conj V) y z =
      ((mass : K) * (fieldReaderClassSize V y : K)) * fieldReaderGram conj V y z := by
  simp only [Matrix.mul_apply, fieldReaderGramMatrix, Matrix.of_apply]
  rw [gram y z]
  by_cases same : fieldReaderClass V y = fieldReaderClass V z
  · rw [ite_eq_left same]
    have term (k : C) : fieldReaderGram conj V y k * fieldReaderGram conj V k z =
        if fieldReaderClass V k = fieldReaderClass V y then
          (mass : K) * ((mass : K) * fieldReaderPhase conj V mass y *
            conj (fieldReaderPhase conj V mass z))
        else 0 := by
      rw [gram y k, gram k z, ← same]
      by_cases hk : fieldReaderClass V k = fieldReaderClass V y
      · rw [ite_eq_left hk, ite_eq_left hk.symm, ite_eq_left hk]
        calc
          _ = ((mass : K) * ((mass : K) * fieldReaderPhase conj V mass y *
              conj (fieldReaderPhase conj V mass z))) *
              (fieldReaderPhase conj V mass k * conj (fieldReaderPhase conj V mass k)) := by ring
          _ = _ := by rw [unit, mul_one]
      · simp only [ite_eq_right hk, ite_eq_right (Ne.symm hk), mul_zero]
    simp_rw [term]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    change (fieldReaderClassSize V y : K) * _ = _
    ring
  · rw [ite_eq_right same, mul_zero]
    apply Finset.sum_eq_zero
    intro k _
    rw [gram y k, gram k z]
    by_cases hk : fieldReaderClass V y = fieldReaderClass V k
    · rw [ite_eq_right (fun no => same (hk.trans no)), mul_zero]
    · rw [ite_eq_right hk, zero_mul]

omit [CharZero K] in
/-- Powers of the field reader Gram matrix are scalar multiples of the Gram matrix. -/
theorem fieldReaderGramMatrix_pow_succ
    (conj : K →+* K) (V : C → I → K) (mass : ℕ)
    (gram : ∀ y z, fieldReaderGram conj V y z =
      if fieldReaderClass V y = fieldReaderClass V z then
        (mass : K) * fieldReaderPhase conj V mass y * conj (fieldReaderPhase conj V mass z)
      else 0)
    (unit : ∀ y, fieldReaderPhase conj V mass y * conj (fieldReaderPhase conj V mass y) = 1)
    (n : ℕ) (y z : C) :
    (fieldReaderGramMatrix conj V ^ (n+1)) y z =
      ((mass : K) * (fieldReaderClassSize V y : K)) ^ n * fieldReaderGram conj V y z := by
  induction n generalizing z with
  | zero => simp only [Nat.zero_add, pow_one, pow_zero, one_mul, fieldReaderGramMatrix, Matrix.of_apply]
  | succ n ih =>
    rw [pow_succ _ (n+1), Matrix.mul_apply]
    simp_rw [ih, mul_assoc]
    rw [← Finset.mul_sum]
    change _ * (fieldReaderGramMatrix conj V * fieldReaderGramMatrix conj V) y z = _
    rw [fieldReaderGramMatrix_square conj V mass gram unit, pow_succ]
    ring

/-- Finiteness of the serial powers on the charged control line forces
all of the field classes to have one common size. -/
theorem fieldReaderClassSize_eq_of_finite_serial_powers
    (e : K →+* ℂ) (conj : K →+* K) (conjugates : ∀ c, e (conj c) = star (e c))
    (V : C → I → K) (mass : ℕ) (positive : 0 < mass)
    (squaredNorm : ∀ y, ∑ p, ‖e (V y p)‖ ^ 2 = (mass : ℝ))
    (split : ∀ y z, fieldReaderSquaredGram conj V mass y z = 0 ∨
      fieldReaderSquaredGram conj V mass y z = 1)
    (finite : (projectiveRay K '' Set.range (fun n : ℕ =>
      fieldReaderGramMatrix conj V ^ (n+1))).Finite) (y z : C) :
    fieldReaderClassSize V y = fieldReaderClassSize V z := by
  let source := Set.range (fun n : ℕ => fieldReaderGramMatrix conj V ^ (n+1))
  let diagonal : Matrix C C K →ₗ[K] (C → K) :=
    { toFun := fun M y => (mass : K)⁻¹ * M y y
      map_add' := by intro A B; funext y; simp only [Matrix.add_apply, Pi.add_apply, mul_add]
      map_smul' := by
        intro a A
        funext y
        simp only [Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  let root (x : C) := (mass : K) * (fieldReaderClassSize V x : K)
  have massNZ : (mass : K) ≠ 0 := Nat.cast_ne_zero.mpr positive.ne'
  have live (x : C) : root x ≠ 0 :=
    mul_ne_zero massNZ (Nat.cast_ne_zero.mpr (fieldReaderClassSize_pos V x).ne')
  have diag := fieldReaderGram_diagonal e conj conjugates V mass squaredNorm
  have gram := fieldReaderGram_class_eq e conj conjugates V mass positive squaredNorm split
  have unit := fieldReaderPhase_mul_conj conj V mass positive diag
  have read (n : ℕ) (x : C) :
      diagonal (fieldReaderGramMatrix conj V ^ ((n+1)+1)) x = root x ^ (n+1) := by
    change (mass : K)⁻¹ * (fieldReaderGramMatrix conj V ^ ((n+1)+1)) x x = _
    rw [fieldReaderGramMatrix_pow_succ conj V mass gram unit, diag, ← mul_assoc]
    dsimp only [root]
    field_simp
  have ratio := finite_power_tables_nonzero_entry_ratio_has_finite_order
    (diagonal '' source) (finite_projectiveRay_image K diagonal source finite)
    root id 1 Nat.one_pos (fun n => diagonal (fieldReaderGramMatrix conj V ^ ((n+1)+1)))
    (fun n => ⟨_, ⟨n+1,rfl⟩, rfl⟩)
    (fun n x => by rw [mul_one]; exact read n x) (live y) (live z)
  have norm := embedded_norm_eq_of_ratio_finiteOrder e (root y) (root z)
    ((map_ne_zero e).mpr (live z)) (isOfFinOrder_iff_pow_eq_one.mpr ratio)
  have same : (mass : ℝ) * (fieldReaderClassSize V y : ℝ) =
      (mass : ℝ) * (fieldReaderClassSize V z : ℝ) := by
    simpa only [root, map_mul, map_natCast, norm_mul, Complex.norm_natCast] using norm
  have cancel := mul_left_cancel₀ (by positivity : (mass : ℝ) ≠ 0) same
  exact_mod_cast cancel

end SymPlGH.Envelope
