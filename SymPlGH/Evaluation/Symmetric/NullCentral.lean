module

public import SymPlGH.Tensor.Opening.NullIdeal

/-!
# A central scalar minus its character value is null

See Section 13. In a monoidal dagger category, a scalar `a` whose square `a ≫ a†` acts
the same on either side of every object (`rightUnitEnd = leftUnitEnd`) slides out of every context
of the null ideal, so the context reads `χ (a ≫ a†)` times a square; if the unit character `χ`
vanishes on `a`, `a` is null at `χ` (`null_of_central`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Tensor.Opening

open CategoryTheory MonoidalCategory SymPlGH.ComplexDagger SymPlGH.CompactOpening

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C}

/-- **A scalar with central square and character value zero is null.** -/
theorem null_of_central (χ : UnitCharacter D) (a : 𝟙_ C ⟶ 𝟙_ C)
    (central : ∀ Y : C, rightUnitEnd Y (a ≫ D.adjoint a) = leftUnitEnd Y (a ≫ D.adjoint a))
    (zero : χ a = 0) : IsNull ({χ} : Set (UnitCharacter D)) a := by
  intro Z₁ Z₂ g ψ hψ
  rw [Set.mem_singleton_iff] at hψ
  subst hψ
  set q := a ≫ D.adjoint a
  have hctx : ctx Z₁ Z₂ q = (Z₁ ◁ (λ_ Z₂).hom) ≫ rightUnitEnd Z₁ q ▷ Z₂ ≫ (Z₁ ◁ (λ_ Z₂).inv) := by
    rw [rightUnitEnd_rightWhisker]
    simp [ctx, leftUnitEnd, ← MonoidalCategory.whiskerLeft_comp]
  have h := scalar_sand_slide q (g ≫ Z₁ ◁ (λ_ Z₂).hom)
  rw [sand, hctx, central, rightWhisker_leftUnitEnd]
  simp only [← Category.assoc] at h ⊢
  rw [h]
  simp only [Category.assoc]
  rw [ψ.map_comp, ψ.map_comp, ψ.map_adjoint, zero, zero_mul, zero_mul]

/-- A scalar acting the same on either side of every object. -/
def CentralScalar (a : 𝟙_ C ⟶ 𝟙_ C) : Prop := ∀ Y : C, rightUnitEnd Y a = leftUnitEnd Y a

omit [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The identity of the unit is a central scalar. -/
theorem centralScalar_id : CentralScalar (𝟙 (𝟙_ C)) := fun Y => by
  simp [rightUnitEnd, leftUnitEnd]

omit [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- Central scalars are closed under composition. -/
theorem centralScalar_comp {a b : 𝟙_ C ⟶ 𝟙_ C} (ha : CentralScalar a) (hb : CentralScalar b) :
    CentralScalar (a ≫ b) := fun Y => by
  have ha' := ha Y
  have hb' := hb Y
  simp only [rightUnitEnd, leftUnitEnd] at ha' hb' ⊢
  rw [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]
  calc (ρ_ Y).inv ≫ (Y ◁ a ≫ Y ◁ b) ≫ (ρ_ Y).hom
      = ((ρ_ Y).inv ≫ Y ◁ a ≫ (ρ_ Y).hom) ≫ ((ρ_ Y).inv ≫ Y ◁ b ≫ (ρ_ Y).hom) := by simp
    _ = ((λ_ Y).inv ≫ a ▷ Y ≫ (λ_ Y).hom) ≫ ((λ_ Y).inv ≫ b ▷ Y ≫ (λ_ Y).hom) := by rw [ha', hb']
    _ = (λ_ Y).inv ≫ (a ▷ Y ≫ b ▷ Y) ≫ (λ_ Y).hom := by simp

omit [Linear ℂ C] [MonoidalLinear ℂ C] in
/-- Central scalars are closed under addition. -/
theorem centralScalar_add {a b : 𝟙_ C ⟶ 𝟙_ C} (ha : CentralScalar a) (hb : CentralScalar b) :
    CentralScalar (a + b) := fun Y => by
  have ha' := ha Y
  have hb' := hb Y
  simp only [rightUnitEnd, leftUnitEnd] at ha' hb' ⊢
  rw [MonoidalPreadditive.whiskerLeft_add, MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp,
    Preadditive.comp_add, Preadditive.add_comp, Preadditive.comp_add, ha', hb']

/-- Central scalars are closed under scalar multiplication. -/
theorem centralScalar_smul (c : ℂ) {a : 𝟙_ C ⟶ 𝟙_ C} (ha : CentralScalar a) :
    CentralScalar (c • a) := fun Y => by
  have ha' := ha Y
  simp only [rightUnitEnd, leftUnitEnd] at ha' ⊢
  rw [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
    Linear.comp_smul, Linear.smul_comp, Linear.comp_smul, ha']

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The adjoint of a central scalar is central. -/
theorem centralScalar_adjoint {a : 𝟙_ C ⟶ 𝟙_ C} (ha : CentralScalar a) :
    CentralScalar (D.adjoint a) := fun Y => by
  have h := congrArg D.adjoint (ha Y)
  have hρ : D.adjoint (ρ_ Y).inv = (ρ_ Y).hom := by rw [← D.adjoint_rightUnitor, D.adjoint_adjoint]
  have hl : D.adjoint (λ_ Y).inv = (λ_ Y).hom := by rw [← D.adjoint_leftUnitor, D.adjoint_adjoint]
  simp only [rightUnitEnd, leftUnitEnd, D.adjoint_comp, D.adjoint_whiskerLeft, D.adjoint_whiskerRight,
    D.adjoint_rightUnitor, D.adjoint_leftUnitor, hρ, hl, Category.assoc] at h ⊢
  exact h

/-- Central scalars are closed under subtraction. -/
theorem centralScalar_sub {a b : 𝟙_ C ⟶ 𝟙_ C} (ha : CentralScalar a) (hb : CentralScalar b) :
    CentralScalar (a - b) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ b]
  exact centralScalar_add ha (centralScalar_smul (-1) hb)

/-- **A central scalar on which the character vanishes is null.** -/
theorem null_of_centralScalar (χ : UnitCharacter D) {a : 𝟙_ C ⟶ 𝟙_ C} (ha : CentralScalar a)
    (zero : χ a = 0) : IsNull ({χ} : Set (UnitCharacter D)) a :=
  null_of_central χ a (centralScalar_comp ha (centralScalar_adjoint ha)) zero

/-- **A central scalar minus its character value is null.** -/
theorem null_sub_value (χ : UnitCharacter D) {a : 𝟙_ C ⟶ 𝟙_ C} (ha : CentralScalar a) :
    IsNull ({χ} : Set (UnitCharacter D)) (a - χ a • 𝟙 (𝟙_ C)) :=
  null_of_centralScalar χ (centralScalar_sub ha (centralScalar_smul _ centralScalar_id)) (by
    rw [χ.map_sub, χ.map_smul, χ.map_id, mul_one, sub_self])

end SymPlGH.Tensor.Opening
