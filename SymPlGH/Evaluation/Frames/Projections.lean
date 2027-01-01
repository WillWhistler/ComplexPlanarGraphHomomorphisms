module

public import SymPlGH.Core.OnePortGramProjection
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Finite type and projections

See Section 13, in coordinates.
A map is represented by its complex matrix; the hypothesis that the
positive powers of a positive map lie on finitely many rays is
`FinitePowerRays`. Each lemma names exactly the matrices whose powers
must be available, and every use supplies those positive powers.
-/

@[expose] public section

namespace SymPlGH.Evaluation.Frames

open Matrix
open scoped Matrix ComplexOrder Kronecker

variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- The positive powers of `T` lie on finitely many rays. -/
def FinitePowerRays (T : Matrix n n ℂ) : Prop :=
  (Set.range fun j : ℕ => projectiveRay ℂ (T ^ (j + 1))).Finite

/-- An orthogonal projection. -/
structure IsOrthProjection (P : Matrix n n ℂ) : Prop where
  idempotent : P * P = P
  hermitian : Pᴴ = P

/-- The identity is an orthogonal projection. -/
theorem IsOrthProjection.one : IsOrthProjection (1 : Matrix n n ℂ) :=
  ⟨by simp, by simp⟩

omit [DecidableEq n] in
/-- Every orthogonal projection is positive semidefinite. -/
theorem IsOrthProjection.posSemidef {P : Matrix n n ℂ} (h : IsOrthProjection P) : P.PosSemidef := by
  have : P = Pᴴ * P := by rw [h.hermitian, h.idempotent]
  rw [this]
  exact posSemidef_conjTranspose_mul_self P

/-- The complement `1 - P` of an orthogonal projection is an orthogonal projection. -/
theorem IsOrthProjection.compl {P : Matrix n n ℂ} (h : IsOrthProjection P) :
    IsOrthProjection (1 - P) := by
  refine ⟨?_, ?_⟩
  · rw [sub_mul, mul_sub, mul_sub, h.idempotent]; simp
  · rw [conjTranspose_sub, conjTranspose_one, h.hermitian]

omit [DecidableEq n] [DecidableEq m] in
/-- The Kronecker product of two orthogonal projections is an orthogonal projection. -/
theorem IsOrthProjection.kronecker {P : Matrix n n ℂ} {Q : Matrix m m ℂ} (hP : IsOrthProjection P)
    (hQ : IsOrthProjection Q) : IsOrthProjection (P ⊗ₖ Q) := by
  refine ⟨?_, ?_⟩
  · rw [← mul_kronecker_mul, hP.idempotent, hQ.idempotent]
  · rw [conjTranspose_kronecker, hP.hermitian, hQ.hermitian]

/-- **Powers rule** (Lemma 13.1): a positive map whose positive powers lie
on finitely many rays is zero or a positive multiple of a projection. -/
theorem powers_rule {T : Matrix n n ℂ} (psd : T.PosSemidef) (finite : FinitePowerRays T) :
    T = 0 ∨ ∃ c : ℝ, 0 < c ∧ ∃ P, IsOrthProjection P ∧ T = (c : ℂ) • P := by
  by_cases zero : T = 0
  · exact Or.inl zero
  obtain ⟨c, hc, P, herm, idem, _, eq⟩ := exists_projector_of_finite_psd_powerRays T psd zero finite
  exact Or.inr ⟨c, hc, P, ⟨idem.eq, herm.eq⟩, eq⟩

omit [DecidableEq n] in
/-- A multiple of an idempotent fixing a nonzero vector is the idempotent itself. -/
theorem smul_eq_self_of_fixed {P : Matrix n n ℂ} {c : ℂ} (idem : P * P = P) {v : n → ℂ} (hv : v ≠ 0)
    (fix : (c • P) *ᵥ v = v) : c = 1 := by
  have hc : c ≠ 0 := by
    rintro rfl
    apply hv
    rw [← fix]
    simp
  have fix' : c • (P *ᵥ v) = v := by rw [← smul_mulVec]; exact fix
  have Pv : P *ᵥ v = c⁻¹ • v := by
    rw [← fix', smul_smul, inv_mul_cancel₀ hc, one_smul, fix']
  have twice : P *ᵥ (P *ᵥ v) = P *ᵥ v := by rw [mulVec_mulVec, idem]
  rw [Pv, mulVec_smul, Pv, smul_smul] at twice
  have : (c⁻¹ * c⁻¹ - c⁻¹) • v = 0 := by rw [sub_smul, twice, sub_self]
  rcases smul_eq_zero.mp this with h | h
  · have h' : c⁻¹ * (c⁻¹ - 1) = 0 := by rw [mul_sub, mul_one]; exact h
    rcases mul_eq_zero.mp h' with h'' | h''
    · exact absurd (inv_eq_zero.mp h'') hc
    · have : c⁻¹ = 1 := sub_eq_zero.mp h''
      exact inv_eq_one.mp this
  · exact absurd h hv

/-- A positive map of finite type fixing a nonzero vector is a projection. -/
theorem projection_of_fixed {T : Matrix n n ℂ} (psd : T.PosSemidef) (finite : FinitePowerRays T)
    {v : n → ℂ} (hv : v ≠ 0) (fix : T *ᵥ v = v) : IsOrthProjection T := by
  rcases powers_rule psd finite with zero | ⟨c, _, P, hP, rfl⟩
  · subst zero
    exact absurd (by simpa using fix.symm) hv
  · rw [smul_eq_self_of_fixed hP.idempotent hv fix, one_smul]
    exact hP

/-- See Section 13: if the compression `PQP` of one projection by another is
a projection, the two commute. -/
theorem commute_of_compression {P Q : Matrix n n ℂ} (hP : IsOrthProjection P) (hQ : IsOrthProjection Q)
    (h : (P * Q * P) * (P * Q * P) = P * Q * P) : P * Q = Q * P := by
  let X := (1 - P) * Q * P
  have gram : Xᴴ * X = 0 := by
    have adj : Xᴴ = P * Q * (1 - P) := by
      simp only [X, conjTranspose_mul, conjTranspose_sub, conjTranspose_one, hP.hermitian,
        hQ.hermitian, Matrix.mul_assoc]
    rw [adj]
    have e1 : P * Q * (1 - P) * ((1 - P) * Q * P) = P * Q * ((1 - P) * (1 - P)) * Q * P := by
      simp only [Matrix.mul_assoc]
    rw [e1, hP.compl.idempotent]
    have e2 : P * Q * (1 - P) * Q * P = P * (Q * Q) * P - (P * Q * P) * (P * Q * P) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
      simp only [← Matrix.mul_assoc, hP.idempotent]
    rw [e2, hQ.idempotent, h, sub_self]
  have zero : X = 0 := conjTranspose_mul_self_eq_zero.mp gram
  have right : Q * P = P * Q * P := by
    have : (1 - P) * Q * P = Q * P - P * Q * P := by
      simp only [Matrix.sub_mul, Matrix.one_mul]
    rw [← sub_eq_zero, ← this]
    exact zero
  have left : P * Q = P * Q * P := by
    have := congrArg conjTranspose right
    simp only [conjTranspose_mul, hP.hermitian, hQ.hermitian, Matrix.mul_assoc] at this
    rw [this]
    simp only [Matrix.mul_assoc, hP.idempotent]
  rw [left, right]

/-- See Section 13: two projections with a common nonzero fixed vector commute,
when the positive powers of `PQP` are available. -/
theorem commute_of_common_fixed {P Q : Matrix n n ℂ} (hP : IsOrthProjection P)
    (hQ : IsOrthProjection Q) (finite : FinitePowerRays (P * Q * P)) {v : n → ℂ} (hv : v ≠ 0)
    (fixP : P *ᵥ v = v) (fixQ : Q *ᵥ v = v) : P * Q = Q * P := by
  have psd : (P * Q * P).PosSemidef := by
    have : P * Q * P = (Q * P)ᴴ * (Q * P) := by
      rw [conjTranspose_mul, hP.hermitian, hQ.hermitian]
      calc P * Q * P = P * (Q * Q) * P := by rw [hQ.idempotent]
        _ = P * Q * (Q * P) := by simp only [Matrix.mul_assoc]
    rw [this]
    exact posSemidef_conjTranspose_mul_self _
  have fix : (P * Q * P) *ᵥ v = v := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, fixP, fixQ, fixP]
  exact commute_of_compression hP hQ (projection_of_fixed psd finite hv fix).idempotent

/-- **The Gram rule** (`B⁺ = c⁻¹B*`; Lemma 13.1 at `Bᴴ * B`): when the Gram of a nonzero map is of finite
type, both Grams are the same positive multiple of projections, and
`B B* B = c B`. -/
theorem gram_rule {B : Matrix m n ℂ} (nonzero : B ≠ 0) (finite : FinitePowerRays (Bᴴ * B)) :
    ∃ c : ℝ, 0 < c ∧ ∃ P P', IsOrthProjection P ∧ IsOrthProjection P' ∧
      Bᴴ * B = (c : ℂ) • P ∧ B * Bᴴ = (c : ℂ) • P' ∧ B * Bᴴ * B = (c : ℂ) • B := by
  rcases powers_rule (posSemidef_conjTranspose_mul_self B) finite with zero | ⟨c, hc, P, hP, eq⟩
  · exact absurd (conjTranspose_mul_self_eq_zero.mp zero) nonzero
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have killed : B * (1 - P) = 0 := by
    apply conjTranspose_mul_self_eq_zero.mp
    have h1 : (B * (1 - P))ᴴ * (B * (1 - P)) = (1 - P) * (Bᴴ * B) * (1 - P) := by
      rw [conjTranspose_mul, conjTranspose_sub, conjTranspose_one, hP.hermitian]
      simp only [Matrix.mul_assoc]
    have h2 : (1 - P) * P = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hP.idempotent, sub_self]
    rw [h1, eq, Matrix.mul_smul, Matrix.smul_mul, h2, Matrix.zero_mul, smul_zero]
  have BP : B * P = B := by
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at killed
    exact killed.symm
  have triple : B * Bᴴ * B = (c : ℂ) • B := by
    rw [Matrix.mul_assoc, eq, Matrix.mul_smul, BP]
  refine ⟨c, hc, P, (c : ℂ)⁻¹ • (B * Bᴴ), hP, ⟨?_, ?_⟩, eq, ?_, triple⟩
  · rw [smul_mul_smul_comm, ← Matrix.mul_assoc, triple, Matrix.smul_mul, smul_smul]
    congr 1
    field_simp
  · rw [conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose, star_inv₀,
      Complex.star_def, Complex.conj_ofReal]
  · rw [smul_smul, mul_inv_cancel₀ hc', one_smul]

omit [DecidableEq m] in
/-- Equality in the contraction bound (Section 13, point lemma): if `1 - B*B`
is positive and `‖Bx‖ = ‖x‖` then `B*B x = x`. -/
theorem gram_fix_of_contraction {B : Matrix m n ℂ} (contraction : (1 - Bᴴ * B).PosSemidef) {x : n → ℂ}
    (norm : star x ⬝ᵥ ((Bᴴ * B) *ᵥ x) = star x ⬝ᵥ x) : (Bᴴ * B) *ᵥ x = x := by
  have zero : star x ⬝ᵥ ((1 - Bᴴ * B) *ᵥ x) = 0 := by
    rw [sub_mulVec, one_mulVec, dotProduct_sub, norm, sub_self]
  have := (contraction.dotProduct_mulVec_zero_iff).mp zero
  rw [sub_mulVec, one_mulVec, sub_eq_zero] at this
  exact this.symm

end SymPlGH.Evaluation.Frames
