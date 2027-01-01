module

public import SymPlGH.Evaluation.Odd.Structure.CrossedLoopsRanges

/-!
# A special dagger Frobenius algebra on a range from the laws cut by the projection (Section 15)

Lemma 15.16 (`μ := s^(1/2) m_C`, `ι := η_C / s^(1/2)`, special with the product `μ` and the unit `ι`).

* `RangeFrobenius.mul_assoc_of_cut`, `unit_mul_of_cut`, `mul_unit_of_cut`, `frobenius_of_cut`: for a product `μ`
  supported on the range of a projection `e`, the laws cut by `e` on the passive legs are the laws written on `H`;
* `RangeFrobenius.ofCut`: **a projection `e`, a product `μ` and a unit `u` of `H` supported on the range of `e`, with
  the laws of a special dagger Frobenius algebra cut by `e` and the special law up to a scalar `s`, give the range
  Frobenius algebra with the product `c μ` and the unit `c⁻¹ u`** for a real `c` with `c² s = 1`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory RangeMaps

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

namespace RangeFrobenius

variable {D : MonoidalDagger C} {H : C} {e : H ⟶ H} {μ : H ⊗ H ⟶ H} {u : 𝟙_ C ⟶ H}
  (e_idem : e ≫ e = e) (tensor_mul : (e ⊗ₘ e) ≫ μ = μ)

include e_idem tensor_mul

/-- The associativity cut by `e` on the passive legs is the associativity written on `H`. -/
theorem mul_assoc_of_cut (h : (μ ⊗ₘ e) ≫ μ = (α_ H H H).hom ≫ (e ⊗ₘ μ) ≫ μ) :
    (μ ▷ H) ≫ μ = (α_ H H H).hom ≫ (H ◁ μ) ≫ μ := by
  rw [← tensor_proj_right μ (whiskerLeft_proj_comp e_idem tensor_mul), h,
    tensor_proj_left μ (whiskerRight_proj_comp e_idem tensor_mul)]

/-- The left unit law cut by `e` is the left unit law written on `H`. -/
theorem unit_mul_of_cut (h : (λ_ H).inv ≫ (u ⊗ₘ e) ≫ μ = e) : (λ_ H).inv ≫ (u ▷ H) ≫ μ = e := by
  rw [← tensor_proj_right u (whiskerLeft_proj_comp e_idem tensor_mul), h]

/-- The right unit law cut by `e` is the right unit law written on `H`. -/
theorem mul_unit_of_cut (h : (ρ_ H).inv ≫ (e ⊗ₘ u) ≫ μ = e) : (ρ_ H).inv ≫ (H ◁ u) ≫ μ = e := by
  rw [← tensor_proj_left u (whiskerRight_proj_comp e_idem tensor_mul), h]

/-- The Frobenius law cut by `e` on the passive legs is the Frobenius law written on `H`. -/
theorem frobenius_of_cut (e_adj : D.adjoint e = e)
    (h : (e ⊗ₘ D.adjoint μ) ≫ (α_ H H H).inv ≫ (μ ⊗ₘ e) = μ ≫ D.adjoint μ) :
    (H ◁ D.adjoint μ) ≫ (α_ H H H).inv ≫ (μ ▷ H) = μ ≫ D.adjoint μ := by
  have hadj : D.adjoint μ ≫ (H ◁ e) = D.adjoint μ := by
    have h1 := congrArg D.adjoint (whiskerLeft_proj_comp e_idem tensor_mul)
    rw [D.adjoint_comp, D.adjoint_whiskerLeft, e_adj] at h1
    exact h1
  have h3 : ((e ▷ H) ▷ H) ≫ (μ ⊗ₘ e) = μ ⊗ₘ e := by
    rw [MonoidalCategory.tensorHom_def, ← MonoidalCategory.comp_whiskerRight_assoc,
      whiskerRight_proj_comp e_idem tensor_mul]
  have hL : (e ⊗ₘ D.adjoint μ) ≫ (α_ H H H).inv ≫ (μ ⊗ₘ e) =
      (H ◁ D.adjoint μ) ≫ (α_ H H H).inv ≫ (μ ⊗ₘ e) := by
    rw [MonoidalCategory.tensorHom_def' e (D.adjoint μ), Category.assoc,
      MonoidalCategory.associator_inv_naturality_left_assoc, h3]
  have hR : (H ◁ D.adjoint μ) ≫ (α_ H H H).inv ≫ (μ ⊗ₘ e) = (H ◁ D.adjoint μ) ≫ (α_ H H H).inv ≫ (μ ▷ H) := by
    rw [MonoidalCategory.tensorHom_def, ← MonoidalCategory.whisker_exchange,
      ← MonoidalCategory.associator_inv_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hadj]
  rw [← hR, ← hL, h]

omit tensor_mul in
/-- **A range Frobenius algebra from the laws cut by the projection** (Lemma 15.16): the product `c μ` and the unit
`c⁻¹ u`, for a real `c` with `c² s = 1` where `μ^* μ = s e`. -/
def ofCut (e_adj : D.adjoint e = e) (mul_proj : μ ≫ e = μ) (tensor_mul : (e ⊗ₘ e) ≫ μ = μ)
    (unit_proj : u ≫ e = u) (mul_assoc : (μ ⊗ₘ e) ≫ μ = (α_ H H H).hom ≫ (e ⊗ₘ μ) ≫ μ)
    (unit_mul : (λ_ H).inv ≫ (u ⊗ₘ e) ≫ μ = e) (mul_unit : (ρ_ H).inv ≫ (e ⊗ₘ u) ≫ μ = e) {s : ℂ}
    (special : D.adjoint μ ≫ μ = s • e)
    (frobenius : (e ⊗ₘ D.adjoint μ) ≫ (α_ H H H).inv ≫ (μ ⊗ₘ e) = μ ≫ D.adjoint μ) (c : ℝ)
    (hc : (c : ℂ) * c * s = 1) : RangeFrobenius D H where
  e := e
  e_idem := e_idem
  e_adj := e_adj
  mul := (c : ℂ) • μ
  mul_supp := by rw [Linear.smul_comp, Linear.comp_smul, mul_proj, tensor_mul]
  unit := (c : ℂ)⁻¹ • u
  unit_supp := by rw [Linear.smul_comp, unit_proj]
  mul_assoc := by
    simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
      Linear.comp_smul, smul_smul]
    rw [mul_assoc_of_cut e_idem tensor_mul mul_assoc]
  unit_mul := by
    have hc0 : (c : ℂ) ≠ 0 := by
      intro h0
      rw [h0, zero_mul, zero_mul] at hc
      exact zero_ne_one hc
    simp only [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, smul_smul]
    rw [mul_inv_cancel₀ hc0, one_smul, unit_mul_of_cut e_idem tensor_mul unit_mul]
  mul_unit := by
    have hc0 : (c : ℂ) ≠ 0 := by
      intro h0
      rw [h0, zero_mul, zero_mul] at hc
      exact zero_ne_one hc
    simp only [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, smul_smul]
    rw [mul_inv_cancel₀ hc0, one_smul, mul_unit_of_cut e_idem tensor_mul mul_unit]
  special := by
    rw [map_smulₛₗ, Linear.smul_comp, Linear.comp_smul, special, smul_smul, smul_smul, Complex.conj_ofReal, hc,
      one_smul]
  frobenius := by
    rw [map_smulₛₗ, Complex.conj_ofReal]
    simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
      Linear.comp_smul, smul_smul]
    rw [frobenius_of_cut e_idem tensor_mul e_adj frobenius]

end RangeFrobenius

end SymPlGH.Evaluation.Odd.Structure
