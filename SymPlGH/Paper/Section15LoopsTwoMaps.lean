module

public import SymPlGH.Evaluation.Frames.Projections
public import SymPlGH.Evaluation.Odd.TypedRules

/-!
# Section 15.12, Step 4 (Lemma 15.64): the projection onto the equalizer of two maps of finite type

Two maps `A B : H → K` with a common left inverse `U` (`U A = U B = 1`) that agree on a nonzero vector `v`,
whose Grams `A* A`, `B* B` and the composite `A* B B* A` have their positive powers on finitely many rays, are
multiples of isometries by one positive number `t`, `A* A = B* B = t`; and `t⁻¹ A* B = t⁻² A* B B* A` is the
orthogonal projection onto the equalizer `{x | A x = B x}`, which contains `v`.

* `twoMaps_projection`: the statement.

In Step 4 this is applied with `A` the adjoint of the left multiplication of the grade-zero algebra and `B` the
right multiplication after the passage, both bent on the cup: the projection `t⁻¹ A* B` is the map
`x ↦ t⁻¹ Σ 𝔴₁ (x ◁ 𝔴₂)` of Step 4.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.Evaluation.Frames
open scoped Matrix ComplexOrder

variable {H K : Type} [Fintype H] [DecidableEq H] [Fintype K] [DecidableEq K]

theorem twoMaps_gram_scalar {A : Matrix K H ℂ} {U : Matrix H K ℂ} (hUA : U * A = 1) (hH : Nonempty H)
    (fA : FinitePowerRays (Aᴴ * A)) : ∃ t : ℝ, 0 < t ∧ Aᴴ * A = (t : ℂ) • (1 : Matrix H H ℂ) := by
  have hA : A ≠ 0 := by
    intro h0
    rw [h0, Matrix.mul_zero] at hUA
    obtain ⟨i⟩ := hH
    have := congrFun (congrFun hUA i) i
    simp at this
  obtain ⟨c, hc, -, -, -, -, -, -, triple⟩ := gram_rule hA fA
  refine ⟨c, hc, ?_⟩
  have e := congrArg (fun X => U * X) triple
  simp only [Matrix.mul_smul] at e
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hUA, Matrix.one_mul] at e
  exact e

theorem twoMaps_real_sq_inv (t : ℝ) (ht : 0 < t) :
    star (((Real.sqrt t)⁻¹ : ℝ) : ℂ) * (((Real.sqrt t)⁻¹ : ℝ) : ℂ) = ((t : ℂ))⁻¹ := by
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt ht.le,
    Complex.ofReal_inv]

/-- **The projection onto the equalizer of two maps of finite type.** If `U A = U B = 1`, `A v = B v` for a
nonzero `v`, and the Grams `A* A`, `B* B` and `A* B B* A` have their positive powers on finitely many rays, then
`A* A = B* B = t` for one positive number `t`, and `t⁻¹ A* B` is the orthogonal projection onto
`{x | A x = B x}`; it fixes `v` and equals `t⁻² A* B B* A`. -/
theorem twoMaps_projection (A B : Matrix K H ℂ) (U : Matrix H K ℂ) (hUA : U * A = 1) (hUB : U * B = 1)
    {v : H → ℂ} (hv : v ≠ 0) (hAv : A *ᵥ v = B *ᵥ v) (fA : FinitePowerRays (Aᴴ * A))
    (fB : FinitePowerRays (Bᴴ * B)) (fAB : FinitePowerRays (Aᴴ * B * Bᴴ * A)) :
    ∃ t : ℝ, 0 < t ∧ Aᴴ * A = (t : ℂ) • (1 : Matrix H H ℂ) ∧ Bᴴ * B = (t : ℂ) • (1 : Matrix H H ℂ) ∧
      IsOrthProjection ((t : ℂ)⁻¹ • (Aᴴ * B)) ∧ ((t : ℂ)⁻¹ • (Aᴴ * B)) *ᵥ v = v ∧
      (∀ x : H → ℂ, ((t : ℂ)⁻¹ • (Aᴴ * B)) *ᵥ x = x ↔ A *ᵥ x = B *ᵥ x) ∧
      (t : ℂ)⁻¹ • (Aᴴ * B) = ((t : ℂ) ^ 2)⁻¹ • (Aᴴ * B * Bᴴ * A) := by
  have hH : Nonempty H := by
    by_contra h
    apply hv
    funext i
    exact absurd ⟨i⟩ h
  obtain ⟨a, ha, hAA⟩ := twoMaps_gram_scalar hUA hH fA
  obtain ⟨b, hb, hBB⟩ := twoMaps_gram_scalar hUB hH fB
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hb' : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  -- the projection `D = b⁻¹ B B*` onto the range of `B`
  set D : Matrix K K ℂ := (b : ℂ)⁻¹ • (B * Bᴴ) with hD
  clear_value D
  have hDh : Dᴴ = D := by
    rw [hD, conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose, star_inv₀, Complex.star_def,
      Complex.conj_ofReal]
  have hDB : D * B = B := by
    rw [hD, Matrix.smul_mul, Matrix.mul_assoc, hBB, Matrix.mul_smul, Matrix.mul_one, smul_smul,
      inv_mul_cancel₀ hb', one_smul]
  have hDi : D * D = D := by
    calc D * D = D * ((b : ℂ)⁻¹ • (B * Bᴴ)) := by rw [← hD]
      _ = (b : ℂ)⁻¹ • (D * B * Bᴴ) := by rw [Matrix.mul_smul, Matrix.mul_assoc]
      _ = D := by rw [hDB, hD]
  -- the compression `P = a⁻¹ A* D A`
  set P : Matrix H H ℂ := (a : ℂ)⁻¹ • (Aᴴ * D * A) with hP
  clear_value P
  have hPe : P = ((a : ℂ) * b)⁻¹ • (Aᴴ * B * Bᴴ * A) := by
    rw [hP, hD, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv]
    simp only [Matrix.mul_assoc]
  have hDA : D *ᵥ (A *ᵥ v) = A *ᵥ v := by rw [hAv, Matrix.mulVec_mulVec, hDB]
  have hPv : P *ᵥ v = v := by
    rw [hP, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hDA, Matrix.mulVec_mulVec, hAA,
      Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ ha', one_smul]
  have hPpsd : P.PosSemidef := by
    set s : ℂ := (((Real.sqrt a)⁻¹ : ℝ) : ℂ)
    have e : P = (s • (D * A))ᴴ * (s • (D * A)) := by
      rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, twoMaps_real_sq_inv a ha,
        conjTranspose_mul, hDh, hP]
      congr 1
      calc Aᴴ * D * A = Aᴴ * (D * D) * A := by rw [hDi]
        _ = Aᴴ * D * (D * A) := by simp only [Matrix.mul_assoc]
    rw [e]
    exact posSemidef_conjTranspose_mul_self _
  have hPf : FinitePowerRays P := by
    rw [hPe]
    exact SymPlGH.Evaluation.Odd.finitePowerRays_smul _ fAB
  have hPo : IsOrthProjection P := projection_of_fixed hPpsd hPf hv hPv
  -- the equalizer: `(1 - D) A P = 0`
  have hAPA : Aᴴ * D * A = (a : ℂ) • P := by rw [hP, smul_smul, mul_inv_cancel₀ ha', one_smul]
  have hzero : (1 - D) * A * P = 0 := by
    apply conjTranspose_mul_self_eq_zero.mp
    have e1 : ((1 - D) * A * P)ᴴ * ((1 - D) * A * P) = P * (Aᴴ * ((1 - D) * (1 - D)) * A) * P := by
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_sub, conjTranspose_one, hDh, hPo.hermitian]
      simp only [Matrix.mul_assoc]
    have e2 : (1 - D) * (1 - D) = 1 - D := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hDi, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
      abel
    have e3 : Aᴴ * (1 - D) * A = (a : ℂ) • (1 : Matrix H H ℂ) - (a : ℂ) • P := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hAA, hAPA]
    rw [e1, e2, e3]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one]
    rw [hPo.idempotent, hPo.idempotent, sub_self]
  have hAP : A * P = D * A * P := by
    have e : (1 - D) * A * P = A * P - D * A * P := by simp only [Matrix.sub_mul, Matrix.one_mul]
    rw [← sub_eq_zero, ← e, hzero]
  -- `T = b⁻¹ B* A` satisfies `T P = P`
  set T : Matrix H H ℂ := (b : ℂ)⁻¹ • (Bᴴ * A) with hT
  clear_value T
  have hTP : T * P = P := by
    have e : U * (A * P) = U * (D * A * P) := by rw [hAP]
    rw [← Matrix.mul_assoc, hUA, Matrix.one_mul] at e
    refine Eq.trans ?_ e.symm
    rw [hD, hT]
    simp only [Matrix.smul_mul, Matrix.mul_smul]
    rw [show U * (B * Bᴴ * A * P) = (U * B) * (Bᴴ * A * P) by simp only [Matrix.mul_assoc], hUB, Matrix.one_mul]
  have hTT : Tᴴ * T = ((a : ℂ) / b) • P := by
    rw [hT, conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose, star_inv₀, Complex.star_def,
      Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hPe, smul_smul]
    congr 1
    · field_simp
    · simp only [Matrix.mul_assoc]
  have hTeq : T = P := by
    have hz : T * (1 - P) = 0 := by
      apply conjTranspose_mul_self_eq_zero.mp
      rw [conjTranspose_mul, conjTranspose_sub, conjTranspose_one, hPo.hermitian]
      calc (1 - P) * Tᴴ * (T * (1 - P)) = (1 - P) * (Tᴴ * T) * (1 - P) := by simp only [Matrix.mul_assoc]
        _ = 0 := by
          rw [hTT, Matrix.mul_smul, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, hPo.idempotent, sub_self,
            Matrix.zero_mul, smul_zero]
    have e : T * (1 - P) = T - T * P := by rw [Matrix.mul_sub, Matrix.mul_one]
    rw [e, hTP, sub_eq_zero] at hz
    exact hz
  -- hence `a = b`
  have hab : (a : ℂ) = b := by
    have e : Tᴴ * T = P := by rw [hTeq, hPo.hermitian, hPo.idempotent]
    rw [hTT] at e
    have hPne : P ≠ 0 := by
      intro h0; apply hv; rw [← hPv, h0, Matrix.zero_mulVec]
    have hc : (a : ℂ) / b = 1 := by
      by_contra hne
      apply hPne
      have e' : ((a : ℂ) / b - 1) • P = 0 := by rw [sub_smul, e, one_smul, sub_self]
      exact (smul_eq_zero.mp e').resolve_left (sub_ne_zero.mpr hne)
    rwa [div_eq_one_iff_eq hb'] at hc
  have hab' : a = b := Complex.ofReal_injective hab
  subst hab'
  -- `P = a⁻¹ A* B`
  have hPAB : (a : ℂ)⁻¹ • (Aᴴ * B) = P := by
    have e := congrArg conjTranspose hTeq
    rw [hPo.hermitian, hT, conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose, star_inv₀,
      Complex.star_def, Complex.conj_ofReal] at e
    exact e
  refine ⟨a, ha, hAA, hBB, hPAB ▸ hPo, hPAB ▸ hPv, fun x => ?_, ?_⟩
  · rw [hPAB]
    constructor
    · intro hx
      have e1 : A *ᵥ x = A *ᵥ (P *ᵥ x) := by rw [hx]
      have e2 : B *ᵥ x = B *ᵥ (P *ᵥ x) := by rw [hx]
      rw [e1, e2, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hAP]
      have e3 : D * A * P = B * (T * P) := by
        rw [hD, hT]
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
      rw [e3, hTP]
    · intro hx
      have hDx : D *ᵥ (A *ᵥ x) = A *ᵥ x := by rw [hx, Matrix.mulVec_mulVec, hDB]
      rw [hP, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hDx, Matrix.mulVec_mulVec, hAA,
        Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ ha', one_smul]
  · rw [hPAB, hPe, sq]

end SymPlGH.Paper.Section15Steps
