module

public import SymPlGH.Evaluation.Odd.Chains.SeedGauge
public import SymPlGH.Evaluation.Odd.Chains.BalancedPassage

/-!
# The passage of the descended probe through the cut wire (Lemma 15.16)

Lemma 15.16 and its proof (`pP` is identified with `D` through `u`, and `χ` is restricted to `D ⊗ pWp`; `b` on
`Np` is followed by `χ` on `M`): through the seed gauge `u : D ≅ pP` the Morita factor `χ : D ⊗ M ⟶ M ⊗ P`
becomes a passage of `P` through `M = pW`, `X̃ = (u^* ⊗ 1_M) χ : P ⊗ M ⟶ M ⊗ P` (`SeedData.cornerPass`).

When `p` commutes with `P` and `M` is supported on the left by `p`:
* `cornerPass_unitary`: `X̃` is unitary;
* `cornerPass_mul`, `cornerPass_unit`: `X̃` is natural for the product and the unit of `P`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

namespace EndAlgebra

namespace FrobeniusProbe

namespace SeedData

open MoritaDict

variable {A : EndAlgebra d} {hl : A.Laws} {hs : A.Snake} {X : A.FrobeniusProbe hl hs}
  (G : X.SeedData)

/-- **The corner passage** `X̃ = (u^* ⊗ 1_M) χ : P ⊗ M ⟶ M ⊗ P`. -/
def cornerPass : X.P ⊗ A.M ⟶ A.M ⊗ X.P := (d.adjoint G.gauge ▷ A.M) ≫ X.chiL

/-- The gauge projection is self-adjoint. -/
theorem p_adjoint : d.adjoint G.p = G.p := by
  rw [← G.v_norm, d.adjoint_comp, d.adjoint_adjoint]

/-- The gauge projection is idempotent. -/
theorem p_idem : G.p ≫ G.p = G.p := by
  calc G.p ≫ G.p = (G.p ≫ G.v) ≫ d.adjoint G.v := by
        rw [Category.assoc, G.v_norm]
    _ = G.p := by rw [G.v_supp, G.v_norm]

/-- The adjoint of the gauge is supported on the gauge projection. -/
theorem gaugeAdj_supp : unitLeft G.p X.P ≫ d.adjoint G.gauge = d.adjoint G.gauge := by
  have h := congrArg d.adjoint G.gauge_supp
  rw [d.adjoint_comp] at h
  have l : d.adjoint (unitLeft G.p X.P) = unitLeft G.p X.P := by
    unfold unitLeft
    simp only [d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_leftUnitor, Category.assoc,
      G.p_adjoint]
    rw [← d.adjoint_leftUnitor, d.adjoint_adjoint]
  rw [l] at h
  exact h

/-- **The corner passage is unitary** when `p` commutes with `P` and `M = pM`. -/
theorem cornerPass_unitary (pP : UnitCommutes G.p X.P) (M_supp : unitLeft G.p A.M = 𝟙 A.M) :
    G.cornerPass ≫ d.adjoint G.cornerPass = 𝟙 _ ∧ d.adjoint G.cornerPass ≫ G.cornerPass = 𝟙 _ := by
  have u1 := X.chiL_unitary.1
  have u2 := X.chiL_unitary.2
  unfold cornerPass
  simp only [d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_adjoint, Category.assoc]
  constructor
  · rw [reassoc_of% u1, ← MonoidalCategory.comp_whiskerRight, G.gauge_range]
    have e : unitLeft G.p X.P ▷ A.M = X.P ◁ unitLeft G.p A.M := by
      have : unitLeft G.p X.P = unitRight G.p X.P := pP
      rw [this]; unfold unitRight unitLeft; monoidal
    rw [e, M_supp, MonoidalCategory.whiskerLeft_id]
  · rw [← MonoidalCategory.comp_whiskerRight_assoc, G.gauge_isometry,
      MonoidalCategory.id_whiskerRight, Category.id_comp, u2]

/-- Left action by the gauge projection is idempotent. -/
theorem unitLeft_idem : unitLeft G.p X.P ≫ unitLeft G.p X.P = unitLeft G.p X.P := by
  unfold unitLeft
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← MonoidalCategory.comp_whiskerRight_assoc, G.p_idem]

/-- The multiplication of the descended probe maps the corner into the corner, when the gauge
    projection commutes with the probe. -/
theorem mulProgram_unitLeft (pP : UnitCommutes G.p X.P) :
    (unitLeft G.p X.P ▷ X.P) ≫ (X.P ◁ unitLeft G.p X.P) ≫ X.mulP = X.mulP ≫ unitLeft G.p X.P := by
  have e1 : unitLeft G.p X.P ▷ X.P = unitLeft G.p (X.P ⊗ X.P) := by unfold unitLeft; monoidal
  have e2 : X.P ◁ unitLeft G.p X.P = unitRight G.p (X.P ⊗ X.P) := by
    have : unitLeft G.p X.P = unitRight G.p X.P := pP
    rw [this]; unfold unitRight; monoidal
  rw [e1, e2, unitRight_natural, ← Category.assoc, unitLeft_natural, Category.assoc,
    ← (show unitLeft G.p X.P = unitRight G.p X.P from pP), G.unitLeft_idem]

/-- The tensor gauge followed by its adjoint is the tensor of the corner projections. -/
theorem gauge_tens :
    ((X.P ◁ d.adjoint G.gauge) ≫ (d.adjoint G.gauge ▷ X.DF.obj)) ≫
      ((X.DF.obj ◁ G.gauge) ≫ (G.gauge ▷ X.P)) =
    (unitLeft G.p X.P ▷ X.P) ≫ (X.P ◁ unitLeft G.p X.P) := by
  calc ((X.P ◁ d.adjoint G.gauge) ≫ (d.adjoint G.gauge ▷ X.DF.obj)) ≫
        ((X.DF.obj ◁ G.gauge) ≫ (G.gauge ▷ X.P))
      = (X.P ◁ d.adjoint G.gauge) ≫ ((d.adjoint G.gauge ▷ X.DF.obj) ≫ (X.DF.obj ◁ G.gauge)) ≫
          (G.gauge ▷ X.P) := by simp only [Category.assoc]
    _ = (X.P ◁ d.adjoint G.gauge) ≫ ((X.P ◁ G.gauge) ≫ (d.adjoint G.gauge ▷ X.P)) ≫
          (G.gauge ▷ X.P) := by rw [← MonoidalCategory.whisker_exchange]
    _ = (X.P ◁ (d.adjoint G.gauge ≫ G.gauge)) ≫ ((d.adjoint G.gauge ≫ G.gauge) ▷ X.P) := by
        simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight,
          Category.assoc]
    _ = _ := by rw [G.gauge_range, MonoidalCategory.whisker_exchange]

/-- **`u^*` is multiplicative** when `p` commutes with `P`. -/
theorem mulProgram_gaugeAdj (he : A.EvNorm) (pP : UnitCommutes G.p X.P) :
    X.mulP ≫ d.adjoint G.gauge =
      ((X.P ◁ d.adjoint G.gauge) ≫ (d.adjoint G.gauge ▷ X.DF.obj)) ≫ X.DF.mul := by
  have iso := G.gauge_isometry
  have mul := G.gauge_mul he
  calc X.mulP ≫ d.adjoint G.gauge = X.mulP ≫ unitLeft G.p X.P ≫ d.adjoint G.gauge := by
        rw [G.gaugeAdj_supp]
    _ = ((unitLeft G.p X.P ▷ X.P) ≫ (X.P ◁ unitLeft G.p X.P)) ≫ X.mulP ≫ d.adjoint G.gauge := by
        rw [← Category.assoc X.mulP, ← G.mulProgram_unitLeft pP]; simp only [Category.assoc]
    _ = ((X.P ◁ d.adjoint G.gauge) ≫ (d.adjoint G.gauge ▷ X.DF.obj)) ≫
          ((((X.DF.obj ◁ G.gauge) ≫ (G.gauge ▷ X.P)) ≫ X.mulP) ≫ d.adjoint G.gauge) := by
        rw [← G.gauge_tens]; simp only [Category.assoc]
    _ = _ := by rw [← mul]; simp only [Category.assoc, iso, Category.comp_id]

/-- **`u^*` is unital.** -/
theorem unitP_gaugeAdj (he : A.EvNorm) : X.unitP ≫ d.adjoint G.gauge = X.DF.unit := by
  rw [← G.gaugeAdj_supp, ← Category.assoc, ← G.gauge_unit he, Category.assoc, G.gauge_isometry,
    Category.comp_id]

/-- **The corner passage is natural for the product of `P`.** -/
theorem cornerPass_mul (he : A.EvNorm) (pP : UnitCommutes G.p X.P) :
    PassMul (A := X.toFrobeniusP' he) G.cornerPass := by
  change (X.mulP ▷ A.M) ≫ G.cornerPass = (α_ X.P X.P A.M).hom ≫ (X.P ◁ G.cornerPass) ≫
    (α_ X.P A.M X.P).inv ≫ (G.cornerPass ▷ X.P) ≫ (α_ A.M X.P X.P).hom ≫ (A.M ◁ X.mulP)
  have rm := X.rel_mul he
  unfold Rel at rm
  calc (X.mulP ▷ A.M) ≫ G.cornerPass
      = ((((X.P ◁ d.adjoint G.gauge) ≫ (d.adjoint G.gauge ▷ X.DF.obj))) ▷ A.M) ≫
          ((X.DF.mul ▷ A.M) ≫ X.chiL) := by
        unfold cornerPass
        rw [← MonoidalCategory.comp_whiskerRight_assoc, G.mulProgram_gaugeAdj he pP,
          MonoidalCategory.comp_whiskerRight_assoc]
    _ = (α_ X.P X.P A.M).hom ≫ (X.P ◁ (d.adjoint G.gauge ▷ A.M)) ≫
          (d.adjoint G.gauge ▷ (X.DF.obj ⊗ A.M)) ≫ (X.DF.obj ◁ X.chiL) ≫
          (α_ X.DF.obj A.M X.P).inv ≫ (X.chiL ▷ X.P) ≫ (α_ A.M X.P X.P).hom ≫
          (A.M ◁ X.mulP) := by
        rw [rm]; unfold tens; monoidal
    _ = (α_ X.P X.P A.M).hom ≫ (X.P ◁ (d.adjoint G.gauge ▷ A.M)) ≫ (X.P ◁ X.chiL) ≫
          (d.adjoint G.gauge ▷ (A.M ⊗ X.P)) ≫
          (α_ X.DF.obj A.M X.P).inv ≫ (X.chiL ▷ X.P) ≫ (α_ A.M X.P X.P).hom ≫
          (A.M ◁ X.mulP) := by rw [← MonoidalCategory.whisker_exchange_assoc]
    _ = _ := by unfold cornerPass; monoidal

/-- **The corner passage passes the unit of `P`.** -/
theorem cornerPass_unit (he : A.EvNorm) :
    PassUnit (A := X.toFrobeniusP' he) G.cornerPass := by
  change (λ_ A.M).inv ≫ (X.unitP ▷ A.M) ≫ G.cornerPass = (ρ_ A.M).inv ≫ (A.M ◁ X.unitP)
  have ru := X.rel_unit he
  unfold Rel at ru
  unfold cornerPass
  rw [← MonoidalCategory.comp_whiskerRight_assoc, G.unitP_gaugeAdj he, ru]
  unfold unitDict; simp

end SeedData

end FrobeniusProbe

end EndAlgebra

end SymPlGH.Evaluation.Odd.Chains
