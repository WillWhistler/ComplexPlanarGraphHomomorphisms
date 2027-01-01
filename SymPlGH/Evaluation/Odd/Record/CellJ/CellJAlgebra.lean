module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJProduct

/-!
# The product and the unit of the comparison code on two pairs of host letters (Lemma 15.17)

Lemma 15.17 (`ν = d_B^(1/2) μ`),
Lemma 15.17 (`μ := s^(1/2) m_C`, `ι := η_C / s^(1/2)`).

At a cut with crossings and a vacuum on the range of its vacuum projection, with `k` the scale of the product of the
vacuum (so that `ν = d_B^(1/2) k m` on each factor) and `J′` the range before the end cuts by `Z` (`jUncutRange`):

* `CutStrands.hostUnit_proj`, `CutStrands.unitPair_totalZero`: the host unit lies in grade zero, so the pair of units
  has total grade zero;
* `CutVacuumCentre.unitPair_jUncutRange`: the pair of units lies in `J′`;
* `CutVacuumCentre.jMul`, `CutVacuumCentre.jUnit`: the product `d_B k² (J′ ⊗ J′) (2) J′` and the unit `ι ⊗ ι / d_B`;
* `jUnit_range`, `jUnit_mul`, `mul_jUnit`: the unit lies in `J′` and is a two-sided unit of the product on `J′`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory SymPlGH SymPlGH.Decision.Spaces.Pair
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Symmetric

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C} {R : PositiveRead D}

attribute [local instance] StrandComponent.positionGroup

namespace CutStrands

variable (K : CutStrands R)

/-- **The host unit lies in grade zero.** -/
theorem hostUnit_proj (g : K.KR.ι × K.KL.ι) :
    K.hostUnitPt ≫ K.hostProj g = if g = 0 then K.hostUnitPt else 0 := by
  by_cases e : g = 0
  · subst e
    rw [ite_eq_left rfl]
    exact K.hostUnit_proj_zero
  · rw [ite_eq_right e]
    have h : K.hostUnitPt ≫ K.hostProj g = K.hostUnitPt ≫ K.hostProj 0 ≫ K.hostProj g := by
      rw [← Category.assoc, K.hostUnit_proj_zero]
    rw [h, K.hostProj_comp_ite, ite_eq_right (Ne.symm e), Limits.comp_zero]

/-- **The pair of units has total grade zero.** -/
theorem unitPair_totalZero : K.unitPair ≫ K.totalZero = K.unitPair := by
  unfold totalZero
  rw [Preadditive.comp_sum, Finset.sum_eq_single 0]
  · rw [ptensor_comp, K.hostUnit_proj, K.hostUnit_proj, ite_eq_left rfl, neg_zero, ite_eq_left rfl]
  · intro g _ hg
    rw [ptensor_comp, K.hostUnit_proj, ite_eq_right hg]
    unfold ptensor
    rw [MonoidalCategory.tensorHom_def, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp,
      Limits.comp_zero]
  · intro h
    exact absurd (Finset.mem_univ 0) h

end CutStrands

namespace CutVacuumCentre

variable {K : CutStrands R} {Cr : CutCrossingsCore K} (W : CutVacuumCentre Cr)

/-- **The pair of units lies in the range before the end cuts.** -/
theorem unitPair_jUncutRange : K.unitPair ≫ W.jUncutRange = K.unitPair := by
  unfold jUncutRange
  rw [← Category.assoc, ptensor_comp, W.hostUnit_loopProjH]
  exact K.unitPair_totalZero

/-- **The product of the comparison code** (Lemma 15.17), with `ν = d_B^(1/2) k m` on each factor: `d_B k²` times
the product before scaling between the projections onto the range. -/
def jMul : (K.hostObj ⊗ K.hostObj) ⊗ (K.hostObj ⊗ K.hostObj) ⟶ K.hostObj ⊗ K.hostObj :=
  ((W.V.dB : ℂ) * (W.k : ℂ) ^ 2) • ((W.jUncutRange ⊗ₘ W.jUncutRange) ≫ Cr.pairMulRaw ≫ W.jUncutRange)

/-- **The unscaled unit of the comparison code** (Lemma 15.17): `ι ⊗ ι / d_B` with `ι = k⁻¹ η`. -/
def jUnit : 𝟙_ C ⟶ K.hostObj ⊗ K.hostObj :=
  (W.k' ^ 2 * ((W.V.dB : ℂ))⁻¹) • K.unitPair

/-- The scales of the product and of the unit multiply to one. -/
theorem jScale_mul : ((W.V.dB : ℂ) * (W.k : ℂ) ^ 2) * (W.k' ^ 2 * ((W.V.dB : ℂ))⁻¹) = 1 := by
  have hd : (W.V.dB : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr W.V.dB_pos.ne'
  have hk : (W.k : ℂ) * W.k' = 1 := W.k_mul
  calc ((W.V.dB : ℂ) * (W.k : ℂ) ^ 2) * (W.k' ^ 2 * ((W.V.dB : ℂ))⁻¹)
      = ((W.k : ℂ) * W.k') ^ 2 * ((W.V.dB : ℂ) * ((W.V.dB : ℂ))⁻¹) := by ring
    _ = 1 := by rw [hk, mul_inv_cancel₀ hd, one_pow, one_mul]

/-- **The unit lies in the range.** -/
theorem jUnit_range : W.jUnit ≫ W.jUncutRange = W.jUnit := by
  unfold jUnit
  rw [Linear.smul_comp, W.unitPair_jUncutRange]

/-- **The unit is a left unit of the product on the range.** -/
theorem jUnit_mul : (λ_ (K.hostObj ⊗ K.hostObj)).inv ≫ (W.jUnit ▷ (K.hostObj ⊗ K.hostObj)) ≫ W.jMul =
    W.jUncutRange := by
  have e1 : (K.unitPair ▷ (K.hostObj ⊗ K.hostObj)) ≫ (W.jUncutRange ⊗ₘ W.jUncutRange) =
      ((𝟙_ C) ◁ W.jUncutRange) ≫ (K.unitPair ▷ (K.hostObj ⊗ K.hostObj)) := by
    rw [MonoidalCategory.tensorHom_def, ← Category.assoc, ← comp_whiskerRight, W.unitPair_jUncutRange,
      ← MonoidalCategory.whisker_exchange]
  have e2 : (λ_ (K.hostObj ⊗ K.hostObj)).inv ≫ ((𝟙_ C) ◁ W.jUncutRange) =
      W.jUncutRange ≫ (λ_ (K.hostObj ⊗ K.hostObj)).inv :=
    (MonoidalCategory.leftUnitor_inv_naturality _).symm
  unfold jMul jUnit
  calc (λ_ (K.hostObj ⊗ K.hostObj)).inv ≫ (((W.k' ^ 2 * ((W.V.dB : ℂ))⁻¹) • K.unitPair) ▷
        (K.hostObj ⊗ K.hostObj)) ≫ (((W.V.dB : ℂ) * (W.k : ℂ) ^ 2) •
        ((W.jUncutRange ⊗ₘ W.jUncutRange) ≫ Cr.pairMulRaw ≫ W.jUncutRange))
      = ((W.V.dB : ℂ) * (W.k : ℂ) ^ 2 * (W.k' ^ 2 * ((W.V.dB : ℂ))⁻¹)) •
          ((λ_ (K.hostObj ⊗ K.hostObj)).inv ≫ (K.unitPair ▷ (K.hostObj ⊗ K.hostObj)) ≫
            (W.jUncutRange ⊗ₘ W.jUncutRange) ≫ Cr.pairMulRaw ≫ W.jUncutRange) := by
        simp only [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, smul_smul]
    _ = W.jUncutRange := by
        rw [W.jScale_mul, one_smul, reassoc_of% e1, reassoc_of% e2, reassoc_of% Cr.pairMulRaw_unit_left,
          W.jUncutRange_idem]

/-- **The unit is a right unit of the product on the range.** -/
theorem mul_jUnit : (ρ_ (K.hostObj ⊗ K.hostObj)).inv ≫ ((K.hostObj ⊗ K.hostObj) ◁ W.jUnit) ≫ W.jMul =
    W.jUncutRange := by
  have e1 : ((K.hostObj ⊗ K.hostObj) ◁ K.unitPair) ≫ (W.jUncutRange ⊗ₘ W.jUncutRange) =
      (W.jUncutRange ▷ 𝟙_ C) ≫ ((K.hostObj ⊗ K.hostObj) ◁ K.unitPair) := by
    rw [MonoidalCategory.tensorHom_def', ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
      W.unitPair_jUncutRange, MonoidalCategory.whisker_exchange]
  have e2 : (ρ_ (K.hostObj ⊗ K.hostObj)).inv ≫ (W.jUncutRange ▷ 𝟙_ C) =
      W.jUncutRange ≫ (ρ_ (K.hostObj ⊗ K.hostObj)).inv :=
    (MonoidalCategory.rightUnitor_inv_naturality _).symm
  unfold jMul jUnit
  calc (ρ_ (K.hostObj ⊗ K.hostObj)).inv ≫ ((K.hostObj ⊗ K.hostObj) ◁
        ((W.k' ^ 2 * ((W.V.dB : ℂ))⁻¹) • K.unitPair)) ≫ (((W.V.dB : ℂ) * (W.k : ℂ) ^ 2) •
        ((W.jUncutRange ⊗ₘ W.jUncutRange) ≫ Cr.pairMulRaw ≫ W.jUncutRange))
      = ((W.V.dB : ℂ) * (W.k : ℂ) ^ 2 * (W.k' ^ 2 * ((W.V.dB : ℂ))⁻¹)) •
          ((ρ_ (K.hostObj ⊗ K.hostObj)).inv ≫ ((K.hostObj ⊗ K.hostObj) ◁ K.unitPair) ≫
            (W.jUncutRange ⊗ₘ W.jUncutRange) ≫ Cr.pairMulRaw ≫ W.jUncutRange) := by
        simp only [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, smul_smul]
    _ = W.jUncutRange := by
        rw [W.jScale_mul, one_smul, reassoc_of% e1, reassoc_of% e2, reassoc_of% Cr.pairMulRaw_unit_right,
          W.jUncutRange_idem]

end CutVacuumCentre

end SymPlGH.Evaluation.Odd.Fine
