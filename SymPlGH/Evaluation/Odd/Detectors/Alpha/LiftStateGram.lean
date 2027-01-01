module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.Lifted

/-!
# The Grams of the states of the total-zero lifts (Lemma 15.16 preamble, Lemma 15.17)

Lemma 15.16 (the lift `X` of `P_B B`, a range in a power `Pⁿ` of the probe, carrying
the tensor of the units), Lemma 15.17.

* `ProbeSide.unitPow_gram`: if the unit of a probe has the Gram `c`, its tensor power `uⁿ` has the Gram `cⁿ`;
* `lstate_gram`: **the state of a total-zero lift, the tensor of the units read through the adjoint inclusion,
  has the Gram `cⁿ`** (the lift fixes the tensor of the units).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.LiftDagger SymPlGH.Decision.Spaces.Pair
  SymPlGH.ComplexDagger SymPlGH.CompactOpening

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d} {D : ChainData d act}

set_option smartUnfolding false in
/-- **The Gram of a tensor power of the unit of a probe** is the power of the Gram of the unit. -/
theorem ProbeSide.unitPow_gram (s : D.ProbeSide) {c : ℂ}
    (hc : s.probe.unit ≫ d.adjoint s.probe.unit = c • 𝟙 (𝟙_ C)) :
    ∀ n, s.unitPow n ≫ d.adjoint (s.unitPow n) = c ^ n • 𝟙 (𝟙_ C)
  | 0 => by
    change 𝟙 (𝟙_ C) ≫ d.adjoint (𝟙 (𝟙_ C)) = c ^ 0 • 𝟙 (𝟙_ C)
    rw [d.adjoint_id, Category.id_comp, pow_zero, one_smul]
  | n + 1 => by
    have ih := ProbeSide.unitPow_gram s hc n
    have hl : d.adjoint (λ_ (𝟙_ C)).inv = (λ_ (𝟙_ C)).hom := by
      rw [← d.adjoint_leftUnitor, d.adjoint_adjoint]
    change ((λ_ (𝟙_ C)).inv ≫ (s.probe.unit ⊗ₘ s.unitPow n)) ≫
      d.adjoint ((λ_ (𝟙_ C)).inv ≫ (s.probe.unit ⊗ₘ s.unitPow n)) = c ^ (n + 1) • 𝟙 (𝟙_ C)
    rw [d.adjoint_comp, DaggerKaroubi.adjoint_tensor d, hl]
    simp only [Category.assoc]
    rw [tensorHom_comp_tensorHom_assoc, hc, ih, MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight,
      MonoidalLinear.whiskerLeft_smul, MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id,
      Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, Iso.inv_hom_id, pow_succ, mul_comm]

variable {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S] {Ξ : Type} {side : Ξ → Pk}
  (X : ∀ x, TotalZeroLift (S (side x)))

/-- **The Gram of the state of a total-zero lift** (Lemma 15.16): the lift fixes the tensor of the units, so its state
has the Gram of the tensor power of the units. -/
theorem lstate_gram (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)
    (x : Ξ) {c : ℂ} (hc : (S (side x)).probe.unit ≫ d.adjoint (S (side x)).probe.unit = c • 𝟙 (𝟙_ C)) :
    lstate X (.inr (.inr x)) ≫ d.adjoint (lstate X (.inr (.inr x))) = c ^ (X x).n • 𝟙 (𝟙_ C) := by
  change ((S (side x)).unitPow (X x).n ≫ d.adjoint (X x).incl) ≫
    d.adjoint ((S (side x)).unitPow (X x).n ≫ d.adjoint (X x).incl) = _
  rw [d.adjoint_comp, d.adjoint_adjoint, ← Category.assoc, lstate_incl X fix x]
  exact ProbeSide.unitPow_gram (S (side x)) hc (X x).n

end SymPlGH.Evaluation.Odd.Detectors.Alpha
