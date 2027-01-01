module

public import SymPlGH.Evaluation.Odd.Detectors.DensityTrace

/-!
# The literal flips and the initial reader (Lemma 15.16, Step 2)

Lemma 15.16: the sum of the `A_s A_s^*` is `|p_t|^2 I = I`, and the block of `H_R` from the `C`-vector
`p_t` to `p_t` is `v ↦ Σ_s A_s v A_s^*`, which is `v` for `v` in `K_D`, `K_D` being commutative; so the
`p_t`-compression of `H_R(vec(v) ⊗ p_t)` is `p_t ⊗ vec(v)`, of norm `|v|`, and as `H_R` is isometric,
`H_R(vec(v) ⊗ p_t) = p_t ⊗ vec(v)`; evaluating `P^+` at the host unit, `R^*(I_Y ⊗ d) = d ⊗ I_Y` gives the initial
reader `R(d ⊗ p_t) = Σ_g z_g ⊗ P_g d`, `z_g := W_g(I_Y)`, with `z_0 = p_t`.

* `kraus_fix_of_commute`: `∑ A_s v A_s^* = v` when `∑ A_s A_s^* = 1` and `v` commutes with the
  `A_s`;
* `eq_of_isometry_compression`: an isometry whose compression of `x` has the norm of `x` sends `x`
  to that compression (the step using the norm `|v|` and the isometry `H_R`);
* `initial_reader`: the initial reader from the atom decomposition `P⁺ = ∑_g W_g ⊗ P_g` of the
  second density projection and the cup naturality `R(d ⊗ I_Y) = I_Y ⊗ d`;
* `reader_vacuum`: `z_0 = p` from the unit flip and `P_g η = [g = 0] η`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors.Density

open Matrix SymPlGH.Evaluation.Frames
open scoped Kronecker ComplexOrder BigOperators

variable {δ υ : Type} [Fintype δ] [DecidableEq δ] [Fintype υ] [DecidableEq υ]

/-- The identity of `Y` as a vector of `C = End(Y)`. -/
def idVec : υ × υ → ℂ := fun c => if c.1 = c.2 then 1 else 0

/-- A matrix of `Y` as a vector of `C`. -/
def vecOf (p : Matrix υ υ ℂ) : υ × υ → ℂ := fun c => p c.1 c.2

/-- Right multiplication by `p` sends the identity vector to the vectorization of `p`. -/
theorem rightMul_idVec (p : Matrix υ υ ℂ) : rightMul p *ᵥ idVec = vecOf p := by
  funext ⟨i, j⟩
  simp only [rightMul, mulVec, dotProduct, kroneckerMap_apply, Matrix.one_apply, transpose_apply, idVec,
    vecOf, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

/-- The second density projection `P⁺ = R(I ⊗ R_p)R^*` on `C ⊗ D`. -/
def densityPlus (R : Matrix ((υ × υ) × δ) (δ × (υ × υ)) ℂ) (p : Matrix υ υ ℂ) :
    Matrix ((υ × υ) × δ) ((υ × υ) × δ) ℂ :=
  R * ((1 : Matrix δ δ ℂ) ⊗ₖ rightMul p) * Rᴴ

/-- `1 ⊗ₖ M` acts on a tensor `d ⊗ z` as `d ⊗ (M z)`. -/
theorem one_kron_mulVec (M : Matrix (υ × υ) (υ × υ) ℂ) (d : δ → ℂ) (z : υ × υ → ℂ) :
    ((1 : Matrix δ δ ℂ) ⊗ₖ M) *ᵥ tens d z = tens d (M *ᵥ z) := by
  funext ⟨x, c⟩
  simp only [mulVec, dotProduct, tens]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
  · simp only [kroneckerMap_apply, one_apply_eq, one_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c' _ => by ring
  · intro x' _ hx; simp [kroneckerMap_apply, one_apply_ne (Ne.symm hx)]
  · simp

/-- `W ⊗ₖ P` acts on a tensor factorwise. -/
theorem kron_mulVec_tens' (W : Matrix (υ × υ) (υ × υ) ℂ)
    (P : Matrix δ δ ℂ) (z : υ × υ → ℂ) (d : δ → ℂ) :
    (W ⊗ₖ P) *ᵥ tens' z d = tens' (W *ᵥ z) (P *ᵥ d) := by
  funext ⟨c, x⟩
  simp only [mulVec, dotProduct, tens', kroneckerMap_apply]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun x' _ => by ring

/-- **The initial reader.** From the cup naturality `R(d ⊗ I_Y) = I_Y ⊗ d` and the atom
decomposition `P⁺ = ∑_g W_g ⊗ P_g`: `R(d ⊗ p) = ∑_g W_g(I_Y) ⊗ P_g d`. -/
theorem initial_reader {g : Type} [Fintype g] {R : Matrix ((υ × υ) × δ) (δ × (υ × υ)) ℂ}
    (unitary : Rᴴ * R = 1) (cup : ∀ d, R *ᵥ tens d idVec = tens' idVec d) (p : Matrix υ υ ℂ)
    (W : g → Matrix (υ × υ) (υ × υ) ℂ) (P : g → Matrix δ δ ℂ)
    (atoms : densityPlus R p = ∑ a, W a ⊗ₖ P a) (d : δ → ℂ) :
    R *ᵥ tens d (vecOf p) = ∑ a, tens' (W a *ᵥ idVec) (P a *ᵥ d) := by
  have back : Rᴴ *ᵥ tens' idVec d = tens d idVec := by
    rw [← cup d, mulVec_mulVec, unitary, one_mulVec]
  have lhs : densityPlus R p *ᵥ tens' idVec d = R *ᵥ tens d (vecOf p) := by
    rw [densityPlus, ← mulVec_mulVec, ← mulVec_mulVec, back, one_kron_mulVec, rightMul_idVec]
  rw [← lhs, atoms, sum_mulVec]
  exact Finset.sum_congr rfl fun a _ => kron_mulVec_tens' _ _ _ _

/-- **The vacuum reading `z_0 = p`.** -/
theorem reader_vacuum {g : Type} [Fintype g] [DecidableEq g] {R : Matrix ((υ × υ) × δ) (δ × (υ × υ)) ℂ}
    {η : δ → ℂ} (hη : η ≠ 0) (flip : UnitFlip R η) (p : Matrix υ υ ℂ)
    (z : g → υ × υ → ℂ) (P : g → Matrix δ δ ℂ) (vac : g) (Pvac : ∀ a, P a *ᵥ η = if a = vac then η else 0)
    (reader : R *ᵥ tens η (vecOf p) = ∑ a, tens' (z a) (P a *ᵥ η)) : z vac = vecOf p := by
  obtain ⟨x, hx⟩ : ∃ x, η x ≠ 0 := Function.ne_iff.mp hη
  rw [flip] at reader
  simp only [Pvac] at reader
  have single : ∑ a, tens' (z a) (if a = vac then η else 0) = tens' (z vac) η := by
    rw [Finset.sum_eq_single vac]
    · simp
    · intro b _ hb
      funext q
      simp [tens', hb]
    · simp
  rw [single] at reader
  funext c
  have e := congrFun reader (c, x)
  simp only [tens'] at e
  exact (mul_right_cancel₀ hx e).symm

end SymPlGH.Evaluation.Odd.Detectors.Density
