module

public import SymPlGH.Evaluation.Odd.Chains.DescendedProduct

/-!
# The unit and the laws of the descended probe (Lemma 15.16)

See Lemma 15.16. The unit of `P` is the cancellation of `χ (η_D ⊗ 1_M)` (`FrobeniusProbe.unitP`), which is
`E`-linear by the unit flip of the host passage (`FrobeniusProbe.unitPhi_linear`).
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

variable {A : EndAlgebra d} {hl : A.Laws} {hs : A.Snake} (X : A.FrobeniusProbe hl hs)

/-- The unit of `D` inserted beside the wire: `M → D M`. -/
def unitT : A.M ⊗ 𝟙_ C ⟶ X.T1.obj := (ρ_ A.M).hom ≫ (λ_ A.M).inv ≫ (X.DF.unit ▷ A.M)

/-- The unit of `D` beside the wire is `E`-linear (the unit flip of the host passage). -/
theorem unitT_linear : wireOn (𝟙_ C) ≫ X.unitT = ((A.M ⊗ A.Md) ◁ X.unitT) ≫ X.T1.act := by
  have r : ((A.M ⊗ A.Md) ◁ X.unitT) ≫ X.T1.act =
      ((A.M ⊗ A.Md) ◁ (ρ_ A.M).hom) ≫
        (((ρ_ (A.M ⊗ A.Md)).inv ≫ ((A.M ⊗ A.Md) ◁ X.DF.unit) ≫ X.c.map) ▷ A.M) ≫
        (α_ X.DF.obj (A.M ⊗ A.Md) A.M).hom ≫ (X.DF.obj ◁ A.wireAct) := by
    simp only [unitT, T1, DaggerModule.transport, DaggerModule.transportAct, wireModule]
    monoidal
  have ex : ((X.DF.unit ▷ (A.M ⊗ A.Md)) ▷ A.M) ≫ (α_ X.DF.obj (A.M ⊗ A.Md) A.M).hom ≫
      (X.DF.obj ◁ A.wireAct) =
      (α_ (𝟙_ C) (A.M ⊗ A.Md) A.M).hom ≫ (𝟙_ C ◁ A.wireAct) ≫ (X.DF.unit ▷ A.M) := by
    rw [MonoidalCategory.associator_naturality_left_assoc, ← MonoidalCategory.whisker_exchange]
  rw [r, X.c_Dunit, MonoidalCategory.comp_whiskerRight, Category.assoc, ex]
  unfold unitT wireOn
  monoidal

/-- The transported unit `χ (η_D ⊗ 1_M) : M → M P`. -/
def unitPhi : A.M ⊗ 𝟙_ C ⟶ A.M ⊗ X.P := X.unitT ≫ X.chi

/-- The transported unit is linear for the wire actions. -/
theorem unitPhi_linear : wireOn (𝟙_ C) ≫ X.unitPhi = ((A.M ⊗ A.Md) ◁ X.unitPhi) ≫ wireOn X.P := by
  unfold unitPhi
  rw [← Category.assoc, X.unitT_linear, Category.assoc, X.chi_linear',
    MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- **The unit of `P`** (Lemma 15.16): `η_P := cancel (χ (η_D ⊗ 1_M))`. -/
def unitP : 𝟙_ C ⟶ X.P := A.cancel X.unitPhi

/-- For a normalized evaluation, `M ◁ unitP` is the transported unit. -/
theorem whiskerLeft_unitP (he : A.EvNorm) : A.M ◁ X.unitP = X.unitPhi :=
  (A.eq_whiskerLeft_cancel he X.unitPhi (by
    have h := X.unitPhi_linear
    simp only [wireOn, Category.assoc] at h
    exact h)).symm

/-- Left whiskering of a right whiskering, written through associators. -/
theorem whiskerLeft_whiskerRight' {W X Y : C} (Z : C) (f : X ⟶ Y) :
    W ◁ (f ▷ Z) = (α_ W X Z).inv ≫ ((W ◁ f) ▷ Z) ≫ (α_ W Y Z).hom := by
  rw [← MonoidalCategory.associator_inv_naturality_middle_assoc, Iso.inv_hom_id, Category.comp_id]

end FrobeniusProbe

end EndAlgebra

end SymPlGH.Evaluation.Odd.Chains
