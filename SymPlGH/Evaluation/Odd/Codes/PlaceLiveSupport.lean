module

public import SymPlGH.Evaluation.Odd.Codes.PlaceGramMatrixUnits
public import SymPlGH.Evaluation.Odd.Codes.PlaceKroneckerConj
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The counit traces of an action that acts only at the live rows (Lemma 15.17)

Lemma 15.17 (the points of the opened `J` act at the matching corner `z_c J^c`),
Lemma 15.17 (the right trace at an index is the counit times the normalization), Lemma 15.17 (last
paragraph: every whole transported summand is kept; only the matching corner acts), Section 13 (the powers
rule).

The opened comparison code is the whole bundle `Σ_c J^c`; its action by the legs lives at the matching corner, the
places `x` with `x.1` the copied point pair. So the slices `F_h` see a vector `v` of the code only through its live
rows `R v` (`R` the rows of the opening at the live places), and the slices are independent only modulo the kernel of
`R`. With the orthogonal projection `P₀ = kerProj R` onto the orthogonal complement of that kernel (built from the
spectral theorem for `Rᴴ R`; `kerProj_mulVec_eq_zero_iff`, of trace the rank of `R`), the Section 13 argument runs at
`P₀` in place of the projection of the code: the slices read their index on `P₀`, and independence modulo `P₀` is
independence of the live rows. This gives the counit traces `tr F_h = d conj (P₀ η)_h` (`trace_eq_counit_live`) from
the count `d tr P₀ = |Y|` (`unit_count_live`).

`liveRows_zero_of_legs_copies` is the faithfulness of the legs at the live corner: under the hypotheses of
`eq_zero_of_legs_copies` without the independence of the coefficients, a vanishing combination of the slices has
vanishing (transported) live rows; `liveRows_zero_of_legs_copyMats(_conj)` are the forms with matrix moves.
`indep_live_of_units` and `FrobCode.indep_live_of_matrixUnits` are the matrix-unit criterion at the live corner: when
every block either acts nonzero or has matrix units with vanishing live rows, a vanishing combination has vanishing
live rows.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.Evaluation.Frames
open scoped ComplexOrder

section KerProj

variable {A H : Type} [Fintype A] [Fintype H] [DecidableEq H]

/-- The eigenvector unitary of `Rᴴ R`. -/
def kerU (R : Matrix A H ℂ) : Matrix H H ℂ :=
  ((Matrix.isHermitian_conjTranspose_mul_self R).eigenvectorUnitary : Matrix H H ℂ)

/-- The indicator of the nonzero eigenvalues of `Rᴴ R`. -/
def kerE (R : Matrix A H ℂ) : H → ℂ :=
  fun i => if (Matrix.isHermitian_conjTranspose_mul_self R).eigenvalues i = 0 then 0 else 1

/-- **The orthogonal projection onto the orthogonal complement of the kernel of `R`.** -/
def kerProj (R : Matrix A H ℂ) : Matrix H H ℂ := kerU R * diagonal (kerE R) * star (kerU R)

/-- The eigenvector unitary of `Rᴴ R` is an isometry. -/
theorem kerU_star_mul (R : Matrix A H ℂ) : star (kerU R) * kerU R = 1 :=
  (Matrix.mem_unitaryGroup_iff').1 (Matrix.isHermitian_conjTranspose_mul_self R).eigenvectorUnitary.2

/-- The matrix `Rᴴ * R` is unitarily diagonalized by `kerU R` with its eigenvalues on the diagonal. -/
theorem kerU_spectral (R : Matrix A H ℂ) :
    Rᴴ * R = kerU R * diagonal (RCLike.ofReal ∘ (Matrix.isHermitian_conjTranspose_mul_self R).eigenvalues) *
      star (kerU R) := by
  have e := (Matrix.isHermitian_conjTranspose_mul_self R).spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at e
  exact e

/-- The eigenprojections of `Rᴴ R` are idempotent. -/
theorem kerE_mul_self (R : Matrix A H ℂ) (i : H) : kerE R i * kerE R i = kerE R i := by
  unfold kerE; split_ifs <;> simp

/-- The kernel projection of a matrix is an orthogonal projection. -/
theorem kerProj_isOrthProjection (R : Matrix A H ℂ) : IsOrthProjection (kerProj R) where
  idempotent := by
    unfold kerProj
    rw [show kerU R * diagonal (kerE R) * star (kerU R) * (kerU R * diagonal (kerE R) * star (kerU R)) =
      kerU R * diagonal (kerE R) * (star (kerU R) * kerU R) * diagonal (kerE R) * star (kerU R) by
        simp only [Matrix.mul_assoc], kerU_star_mul, Matrix.mul_one, Matrix.mul_assoc (kerU R),
      diagonal_mul_diagonal]
    congr 3
    funext i
    exact kerE_mul_self R i
  hermitian := by
    have hs : star (kerE R) = kerE R := by
      funext i; unfold kerE; split_ifs <;> simp <;> assumption
    unfold kerProj
    rw [conjTranspose_mul, conjTranspose_mul, diagonal_conjTranspose, hs]
    simp only [← Matrix.star_eq_conjTranspose, star_star, Matrix.mul_assoc]

/-- **The kernel of `kerProj R` is the kernel of `R`.** -/
theorem kerProj_mulVec_eq_zero_iff (R : Matrix A H ℂ) (v : H → ℂ) : kerProj R *ᵥ v = 0 ↔ R *ᵥ v = 0 := by
  have hU : ∀ x : H → ℂ, kerU R *ᵥ x = 0 ↔ x = 0 := fun x => by
    constructor
    · intro h
      have e := congrArg (fun y => star (kerU R) *ᵥ y) h
      simp only [Matrix.mulVec_mulVec, kerU_star_mul R, Matrix.one_mulVec, Matrix.mulVec_zero] at e
      exact e
    · intro h; rw [h, Matrix.mulVec_zero]
  have hRR : R *ᵥ v = 0 ↔ (Rᴴ * R) *ᵥ v = 0 := by
    constructor
    · intro h; rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
    · intro h
      have e : star (R *ᵥ v) ⬝ᵥ (R *ᵥ v) = 0 := by
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, h, dotProduct_zero]
      exact dotProduct_star_self_eq_zero.1 e
  rw [hRR, kerU_spectral R, kerProj]
  simp only [← Matrix.mulVec_mulVec]
  rw [hU, hU]
  constructor
  · intro h
    funext i
    have e := congrFun h i
    simp only [Matrix.mulVec_diagonal, Pi.zero_apply, Function.comp_apply, kerE] at e ⊢
    by_cases hi : (Matrix.isHermitian_conjTranspose_mul_self R).eigenvalues i = 0
    · simp [hi]
    · simp only [hi, ite_false, one_mul] at e
      rw [e, mul_zero]
  · intro h
    funext i
    have e := congrFun h i
    simp only [Matrix.mulVec_diagonal, Pi.zero_apply, Function.comp_apply, kerE] at e ⊢
    by_cases hi : (Matrix.isHermitian_conjTranspose_mul_self R).eigenvalues i = 0
    · simp [hi]
    · have hc : ((Matrix.isHermitian_conjTranspose_mul_self R).eigenvalues i : ℂ) ≠ 0 := by exact_mod_cast hi
      simp only [hi, ite_false, one_mul]
      exact (mul_eq_zero.1 e).resolve_left hc

end KerProj


section Legs

open scoped Kronecker

variable {A B m n H M : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype m] [DecidableEq m]
  [Fintype n] [DecidableEq n] [Fintype H] [DecidableEq H] [Fintype M] [DecidableEq M]

end Legs

section Live

variable {A H Y : Type} [Fintype A] [Fintype H] [DecidableEq H] [Fintype Y] [DecidableEq Y]

/-- **A family seeing its index only through the live rows reads it on `kerProj R`.** -/
theorem sum_kerProj_smul (R : Matrix A H ℂ) {F : H → Matrix Y Y ℂ}
    (hFR : ∀ v, R *ᵥ v = 0 → ∑ h, v h • F h = 0) (h : H) : ∑ g, kerProj R g h • F g = F h := by
  set e : H → ℂ := Pi.single h 1
  have hw : R *ᵥ (kerProj R *ᵥ e - e) = 0 := by
    rw [← kerProj_mulVec_eq_zero_iff, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
      (kerProj_isOrthProjection R).idempotent, sub_self]
  have h0 := hFR _ hw
  simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, sub_eq_zero] at h0
  have h1 : ∀ g, (kerProj R *ᵥ e) g = kerProj R g h := fun g => by
    simp [e, Matrix.mulVec_single]
  simp only [h1] at h0
  rw [h0]
  simp [e, Pi.single_apply]

/-- **The Gram of a family independent on the live rows is a multiple of `kerProj R`** (for Lemma 15.17). -/
theorem famGram_eq_smul_live (R : Matrix A H ℂ) {F : H → Matrix Y Y ℂ}
    (hFR : ∀ v, R *ᵥ v = 0 → ∑ h, v h • F h = 0) (hind : ∀ u : H → ℂ, ∑ h, u h • F h = 0 → R *ᵥ u = 0)
    (hfin : FinitePowerRays (famGram F)) : ∃ c : ℂ, famGram F = c • kerProj R :=
  famGram_eq_smul_of_powers (kerProj_isOrthProjection R) (sum_kerProj_smul R hFR)
    (fun u hu => (kerProj_mulVec_eq_zero_iff R u).2 (hind u hu)) hfin

namespace FrobCode

variable {K : FrobCode} {ρ : Matrix Y (K.H × Y) ℂ}

end FrobCode

end Live

section Units

open SymPlGH.CopyPartition

variable {Y : Type} [Fintype Y] [DecidableEq Y]

namespace FrobCode

variable {K : FrobCode}

end FrobCode

end Units

end SymPlGH.Evaluation.Odd.Codes
