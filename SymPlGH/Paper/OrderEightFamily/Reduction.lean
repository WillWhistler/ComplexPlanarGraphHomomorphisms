module

public import SymPlGH.Paper.OrderEightFamily.FastCheck
public import SymPlGH.Paper.OrderEightFamily.GroupTypeInvariance

/-!
# From a matrix of the class to its phases and its core

A matrix `M` of the class with entries `i ^ A x y` is `i ^ A 0 0` times `D K D`, where
`D = diag (i ^ δ)` with `δ x = A x 0 - A 0 0` (the phases, `δ 0 = 0`) and `K` is a core (first
row and column `1`, rows pairwise orthogonal or equal). Finite type of `M` makes the values of the
path with a loop at the middle vertex (F4) and of the path of two double edges (F5) torsion, and
these are the corresponding values of `K` up to units at the terminals.
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEightFamily

open SymPlGH SymPlGH.Paper SymPlGH.FiniteType SymPlGH.Paper.OpeningTorsion
open scoped ComplexConjugate

/-! ### Exponents -/

theorem gpow_injective : Function.Injective gpow := by decide

theorem cpow_injective : Function.Injective cpow := fun a b h => by
  rw [cpow_eq_gpow, cpow_eq_gpow] at h
  exact gpow_injective (GaussianInt.toComplex_injective h)

theorem exists_cpow_of_isFourthRoot {z : ℂ} (hz : IsFourthRoot z) : ∃ k, cpow k = z := by
  rcases hz with rfl | rfl | rfl | rfl
  · exact ⟨0, by rw [cpow_eq_gpow]; simp [gpow]⟩
  · exact ⟨2, by rw [cpow_eq_gpow]; simp [gpow]⟩
  · exact ⟨1, by rw [cpow_eq_gpow]; simp [gpow, GaussianInt.toComplex_def']⟩
  · exact ⟨3, by rw [cpow_eq_gpow]; simp [gpow, GaussianInt.toComplex_def']⟩

theorem cpow_ne_zero (k : ZMod 4) : cpow k ≠ 0 := by
  rw [cpow_eq_gpow, Ne, GaussianInt.toComplex_eq_zero]; revert k; decide

/-- A matrix with entries in `{±1, ±i}` is a matrix of exponents. -/
theorem exists_exponents {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (h : ∀ x y, IsFourthRoot (M x y)) :
    ∃ A : Fin n → Fin n → ZMod 4, M = ofExponents A := by
  choose A hA using fun x y => exists_cpow_of_isFourthRoot (h x y)
  exact ⟨A, by ext x y; exact (hA x y).symm⟩

/-! ### Torsion and units -/

theorem hasTorsionRatios_of_mul {ι : Type} {f : ι → ℂ} {u : ι → ℂ} (hu0 : ∀ i, u i ≠ 0)
    (hu : ∀ i, ∃ k, 0 < k ∧ u i ^ k = 1) (h : HasTorsionRatios fun i => u i * f i) :
    HasTorsionRatios f := by
  intro i j hi hj
  have h1 := h i j (mul_ne_zero (hu0 i) hi) (mul_ne_zero (hu0 j) hj)
  obtain ⟨a, ha, hpa⟩ := h1.exists_pow_eq_one
  obtain ⟨b, hb, hpb⟩ := hu i
  obtain ⟨c, hc, hpc⟩ := hu j
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨a * (b * c), by positivity, ?_⟩
  have hq : f i / f j = (u i * f i) / (u j * f j) * (u j / u i) := by
    rw [div_mul_div_comm, show u i * f i * u j = f i * (u i * u j) by ring,
      show u j * f j * u i = f j * (u i * u j) by ring,
      mul_div_mul_right _ _ (mul_ne_zero (hu0 i) (hu0 j))]
  have e1 : u j ^ (a * (b * c)) = 1 := by
    rw [show a * (b * c) = c * (a * b) by ring, pow_mul, hpc, one_pow]
  have e2 : u i ^ (a * (b * c)) = 1 := by
    rw [show a * (b * c) = b * (a * c) by ring, pow_mul, hpb, one_pow]
  rw [hq, mul_pow, pow_mul, hpa, one_pow, one_mul, div_pow, e1, e2, div_one]

theorem cpow_pow_four' (k : ZMod 4) : ∃ m, 0 < m ∧ cpow k ^ m = 1 := ⟨4, by norm_num, cpow_pow_four k⟩

theorem isOfFinOrder_cpow (k : ZMod 4) : IsOfFinOrder (cpow k) :=
  isOfFinOrder_iff_pow_eq_one.mpr ⟨4, by norm_num, cpow_pow_four k⟩

/-! ### The core of a matrix of the class -/

section Core

variable {n : ℕ} [NeZero n]

/-- The normalised exponents `A x y - A 0 0`. -/
def normExp (A : Fin n → Fin n → ZMod 4) (x y : Fin n) : ZMod 4 := A x y - A 0 0

/-- The phases: `δ x = A x 0 - A 0 0`. -/
def diagExp (A : Fin n → Fin n → ZMod 4) (x : Fin n) : ZMod 4 := normExp A x 0

/-- The core exponents. -/
def coreExp (A : Fin n → Fin n → ZMod 4) (x y : Fin n) : ZMod 4 :=
  normExp A x y - diagExp A x - diagExp A y

theorem normExp_eq (A : Fin n → Fin n → ZMod 4) :
    normExp A = dkdExponent (coreExp A) (diagExp A) := by
  funext x y; simp only [dkdExponent, coreExp]; ring

theorem diagExp_zero (A : Fin n → Fin n → ZMod 4) : diagExp A 0 = 0 := by
  simp [diagExp, normExp]

theorem ofExponents_normExp (A : Fin n → Fin n → ZMod 4) :
    ofExponents A = cpow (A 0 0) • ofExponents (normExp A) := by
  ext x y
  simp only [ofExponents, normExp, Matrix.smul_apply, smul_eq_mul, ← cpow_add]
  congr 1; ring

omit [NeZero n] in
theorem sum_cpow_mul_conj (a b : Fin n → ZMod 4) :
    ∑ z, cpow (a z) * conj (cpow (b z)) = ∑ z, cpow (a z - b z) := by
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [conj_cpow, ← cpow_add, sub_eq_add_neg]

theorem cpow_mul_conj_self (a : ZMod 4) : cpow a * conj (cpow a) = 1 := by
  rw [conj_cpow, ← cpow_add, add_neg_cancel]; simp [cpow]

/-- **The core of a matrix of the class** (Section 46.4 of the paper): `K x y = M x y / (d x d y)`
after the scalar `M 0 0⁻¹`, with `d x = M x 0`, is a core. -/
theorem isCore_coreExp {A : Fin n → Fin n → ZMod 4}
    (hM : IsQuaternaryTwinnedHadamard (ofExponents A)) : IsCore (ofExponents (coreExp A)) := by
  have hsymm : ∀ x y, A x y = A y x := fun x y => cpow_injective (hM.symm x y)
  refine ⟨fun x y => ?_, fun x y => isFourthRoot_cpow _, fun x => ?_, fun x y => ?_⟩
  · simp only [ofExponents, coreExp, normExp, hsymm x y]; congr 1; ring
  · simp only [ofExponents, coreExp, diagExp, normExp, hsymm x 0]
    rw [show A 0 x - A 0 0 - (A 0 0 - A 0 0) - (A 0 x - A 0 0) = 0 by ring]; simp [cpow]
  · rcases hM.rows x y with h | ⟨t, ht⟩
    · left
      simp only [ofExponents, sum_cpow_mul_conj] at h ⊢
      have : ∀ z, coreExp A x z - coreExp A y z =
          (A x z - A y z) + (diagExp A y - diagExp A x) := fun z => by
        simp only [coreExp, normExp]; ring
      simp only [this, cpow_add, ← Finset.sum_mul, h, zero_mul]
    · right
      intro z
      simp only [ofExponents] at ht ⊢
      congr 1
      have e : cpow (A x z - A y z) = cpow (A x 0 - A y 0) := by
        rw [sub_eq_add_neg, cpow_add, ← conj_cpow, sub_eq_add_neg, cpow_add, ← conj_cpow, ht z, ht 0,
          mul_assoc, cpow_mul_conj_self, mul_assoc, cpow_mul_conj_self]
      have e' := cpow_injective e
      simp only [coreExp, diagExp, normExp]
      linear_combination e'

omit [NeZero n] in
/-- The value of F4 for `D K D` is that of `K` times the unit `i ^ (δ x + δ y)`. -/
theorem loopPath_dkd (Kx : Fin n → Fin n → ZMod 4) (δ : Fin n → ZMod 4) (p : Fin 2 → Fin n) :
    (∑ c, ofExponents (dkdExponent Kx δ) (p 0) c ^ 1 * ofExponents (dkdExponent Kx δ) (p 1) c ^ 1 *
      ofExponents (dkdExponent Kx δ) c c ^ 1) =
      cpow (δ (p 0) + δ (p 1)) * loopPathValue (ofExponents Kx) p := by
  simp only [loopPathValue, ofExponents, pow_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [dkdExponent, ← cpow_add]
  congr 1
  have : (4 : ZMod 4) = 0 := rfl
  linear_combination (δ z) * this

omit [NeZero n] in
/-- The value of F5 for `D K D` is that of `K` times the unit `i ^ (2 δ x + 2 δ y)`. -/
theorem doublePath_dkd (Kx : Fin n → Fin n → ZMod 4) (δ : Fin n → ZMod 4) (p : Fin 2 → Fin n) :
    (∑ c, ofExponents (dkdExponent Kx δ) (p 0) c ^ 2 * ofExponents (dkdExponent Kx δ) (p 1) c ^ 2 *
      ofExponents (dkdExponent Kx δ) c c ^ 0) =
      cpow (2 * δ (p 0) + 2 * δ (p 1)) * doublePathValue (ofExponents Kx) p := by
  simp only [doublePathValue, ofExponents, pow_zero, mul_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [dkdExponent, ← cpow_natCast_mul, Nat.cast_ofNat, ← cpow_add]
  congr 1
  have : (4 : ZMod 4) = 0 := rfl
  linear_combination (δ z) * this

omit [NeZero n] in
/-- **F4 and F5 for the core.** If `D K D` has finite type, the values of the path with a loop at
the middle vertex and of the path of two double edges are torsion for `K`. -/
theorem core_paths_torsion (Kx : Fin n → Fin n → ZMod 4) (δ : Fin n → ZMod 4)
    (hM : FiniteType (ofExponents (dkdExponent Kx δ))) :
    HasTorsionRatios (loopPathValue (ofExponents Kx)) ∧
      HasTorsionRatios (doublePathValue (ofExponents Kx)) := by
  have hT := ordinary_twoTerminal_torsion _ ((finiteType_iff_ordinaryFRT _).1 hM)
  refine ⟨hasTorsionRatios_of_mul (u := fun p => cpow (δ (p 0) + δ (p 1))) (fun _ => cpow_ne_zero _)
    (fun _ => cpow_pow_four' _) ?_,
    hasTorsionRatios_of_mul (u := fun p => cpow (2 * δ (p 0) + 2 * δ (p 1)))
      (fun _ => cpow_ne_zero _) (fun _ => cpow_pow_four' _) ?_⟩
  · have := hT _ (star2_mem _ 1 1 1)
    convert this using 2 with p
    exact (loopPath_dkd Kx δ p).symm
  · have := hT _ (star2_mem _ 2 2 0)
    convert this using 2 with p
    exact (doublePath_dkd Kx δ p).symm

end Core

end SymPlGH.Paper.OrderEightFamily
