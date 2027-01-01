module

public import SymPlGH.Evaluation.Odd.Chains.MoritaDescent

/-!
# Transport of structure along a unitary Morita factor (Lemma 15.16)

See Lemma 15.16 and its proof: the product of `P` is defined by
`1_M ⊗ m_P := χ (m_D ⊗ 1_M)(1_D ⊗ χ^*)(χ^* ⊗ 1_P)` on `M P P`, and its unit and coproduct likewise;
they are special and dagger Frobenius, as those of `D` are.

A *dictionary* through a wire `M` is a map `u : Y ⊗ M ⟶ M ⊗ X`, read as identifying `Y` (a word in the
probe `D`) with `X` (the corresponding word in `P`) across `M`. A map `g : Y₁ ⟶ Y₂` corresponds to
`f : X₁ ⟶ X₂` (`MoritaDict.Rel u₁ u₂ g f`) when `(g ⊗ 1_M) u₂ = u₁ (1_M ⊗ f)`. Dictionaries tensor
(`MoritaDict.tens`: the second factor crosses first, then the first), and the relation is closed under
composition, both whiskerings, the coherence isomorphisms and, for unitary dictionaries, adjoints.
When `1_M ⊗ -` is injective the corresponding map is unique (`MoritaDict.Rel.unique`). So every
identity between composites of the structure maps of `D` holds for the corresponding maps of `P`:
this is how the laws of the descended probe follow from those of `D`.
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

namespace MoritaDict

variable {M : C}

/-- `g` on the `D`-side corresponds to `f` on the `P`-side across the dictionaries `u₁`, `u₂`. -/
def Rel {Y₁ X₁ Y₂ X₂ : C} (u₁ : Y₁ ⊗ M ⟶ M ⊗ X₁) (u₂ : Y₂ ⊗ M ⟶ M ⊗ X₂) (g : Y₁ ⟶ Y₂)
    (f : X₁ ⟶ X₂) : Prop :=
  (g ▷ M) ≫ u₂ = u₁ ≫ (M ◁ f)

/-- The tensor product of two dictionaries: `u'` crosses first, then `u`. -/
def tens {Y X Y' X' : C} (u₁ : Y ⊗ M ⟶ M ⊗ X) (u₂ : Y' ⊗ M ⟶ M ⊗ X') :
    (Y ⊗ Y') ⊗ M ⟶ M ⊗ (X ⊗ X') :=
  (α_ Y Y' M).hom ≫ (Y ◁ u₂) ≫ (α_ Y M X').inv ≫ (u₁ ▷ X') ≫ (α_ M X X').hom

variable (M) in
/-- The dictionary of the empty word. -/
def unitDict : 𝟙_ C ⊗ M ⟶ M ⊗ 𝟙_ C := (λ_ M).hom ≫ (ρ_ M).inv

variable (d) in
/-- A unitary dictionary. -/
def Unitary {Y X : C} (u₁ : Y ⊗ M ⟶ M ⊗ X) : Prop :=
  u₁ ≫ d.adjoint u₁ = 𝟙 (Y ⊗ M) ∧ d.adjoint u₁ ≫ u₁ = 𝟙 (M ⊗ X)

section

variable {Y₁ X₁ Y₂ X₂ Y₃ X₃ : C} {u₁ : Y₁ ⊗ M ⟶ M ⊗ X₁} {u₂ : Y₂ ⊗ M ⟶ M ⊗ X₂}
  {u₃ : Y₃ ⊗ M ⟶ M ⊗ X₃}

/-- Identities are related along any Morita dictionary. -/
theorem Rel.id (u₁ : Y₁ ⊗ M ⟶ M ⊗ X₁) : Rel u₁ u₁ (𝟙 Y₁) (𝟙 X₁) := by
  simp [Rel]

/-- The relation along Morita dictionaries is preserved by composition. -/
theorem Rel.comp {g : Y₁ ⟶ Y₂} {f : X₁ ⟶ X₂} {g' : Y₂ ⟶ Y₃} {f' : X₂ ⟶ X₃}
    (h : Rel u₁ u₂ g f) (h' : Rel u₂ u₃ g' f') : Rel u₁ u₃ (g ≫ g') (f ≫ f') := by
  unfold Rel at *
  rw [MonoidalCategory.comp_whiskerRight, Category.assoc, h', ← Category.assoc, h,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- The relation along Morita dictionaries is preserved by right whiskering. -/
theorem Rel.whiskerRight {g : Y₁ ⟶ Y₂} {f : X₁ ⟶ X₂} (h : Rel u₁ u₂ g f) {Y' X' : C}
    (u' : Y' ⊗ M ⟶ M ⊗ X') : Rel (tens u₁ u') (tens u₂ u') (g ▷ Y') (f ▷ X') := by
  unfold Rel at *
  calc ((g ▷ Y') ▷ M) ≫ tens u₂ u'
      = (α_ Y₁ Y' M).hom ≫ (g ▷ (Y' ⊗ M)) ≫ (Y₂ ◁ u') ≫ (α_ Y₂ M X').inv ≫ (u₂ ▷ X') ≫
          (α_ M X₂ X').hom := by unfold tens; monoidal
    _ = (α_ Y₁ Y' M).hom ≫ (Y₁ ◁ u') ≫ (g ▷ (M ⊗ X')) ≫ (α_ Y₂ M X').inv ≫ (u₂ ▷ X') ≫
          (α_ M X₂ X').hom := by rw [MonoidalCategory.whisker_exchange_assoc]
    _ = (α_ Y₁ Y' M).hom ≫ (Y₁ ◁ u') ≫ (α_ Y₁ M X').inv ≫ (((g ▷ M) ≫ u₂) ▷ X') ≫
          (α_ M X₂ X').hom := by monoidal
    _ = tens u₁ u' ≫ (M ◁ (f ▷ X')) := by rw [h]; unfold tens; monoidal

/-- The relation along Morita dictionaries is preserved by left whiskering. -/
theorem Rel.whiskerLeft {g : Y₁ ⟶ Y₂} {f : X₁ ⟶ X₂} (h : Rel u₁ u₂ g f) {Y X : C}
    (u : Y ⊗ M ⟶ M ⊗ X) : Rel (tens u u₁) (tens u u₂) (Y ◁ g) (X ◁ f) := by
  unfold Rel at *
  calc ((Y ◁ g) ▷ M) ≫ tens u u₂
      = (α_ Y Y₁ M).hom ≫ (Y ◁ ((g ▷ M) ≫ u₂)) ≫ (α_ Y M X₂).inv ≫ (u ▷ X₂) ≫
          (α_ M X X₂).hom := by unfold tens; monoidal
    _ = (α_ Y Y₁ M).hom ≫ (Y ◁ u₁) ≫ (Y ◁ (M ◁ f)) ≫ (α_ Y M X₂).inv ≫ (u ▷ X₂) ≫
          (α_ M X X₂).hom := by rw [h, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = (α_ Y Y₁ M).hom ≫ (Y ◁ u₁) ≫ (α_ Y M X₁).inv ≫ (u ▷ X₁) ≫ ((M ⊗ X) ◁ f) ≫
          (α_ M X X₂).hom := by
        rw [MonoidalCategory.associator_inv_naturality_right_assoc,
          MonoidalCategory.whisker_exchange_assoc]
    _ = tens u u₁ ≫ (M ◁ (X ◁ f)) := by unfold tens; monoidal

end

section

variable {Y X Y' X' Y'' X'' : C} (u : Y ⊗ M ⟶ M ⊗ X) (u' : Y' ⊗ M ⟶ M ⊗ X')
  (u'' : Y'' ⊗ M ⟶ M ⊗ X'')

/-- Associators are related along tensored Morita dictionaries. -/
theorem Rel.assoc : Rel (tens (tens u u') u'') (tens u (tens u' u''))
    (α_ Y Y' Y'').hom (α_ X X' X'').hom := by
  unfold Rel tens; monoidal

/-- Inverse associators are related along tensored Morita dictionaries. -/
theorem Rel.assoc_inv : Rel (tens u (tens u' u'')) (tens (tens u u') u'')
    (α_ Y Y' Y'').inv (α_ X X' X'').inv := by
  unfold Rel tens; monoidal

/-- Left unitors are related along Morita dictionaries. -/
theorem Rel.leftUnitor : Rel (tens (unitDict M) u) u (λ_ Y).hom (λ_ X).hom := by
  unfold Rel tens unitDict; monoidal

/-- Inverse left unitors are related along Morita dictionaries. -/
theorem Rel.leftUnitor_inv : Rel u (tens (unitDict M) u) (λ_ Y).inv (λ_ X).inv := by
  unfold Rel tens unitDict; monoidal

/-- Right unitors are related along Morita dictionaries. -/
theorem Rel.rightUnitor : Rel (tens u (unitDict M)) u (ρ_ Y).hom (ρ_ X).hom := by
  unfold Rel tens unitDict; monoidal

/-- Inverse right unitors are related along Morita dictionaries. -/
theorem Rel.rightUnitor_inv : Rel u (tens u (unitDict M)) (ρ_ Y).inv (ρ_ X).inv := by
  unfold Rel tens unitDict; monoidal

end

section

variable {Y₁ X₁ Y₂ X₂ : C} {u₁ : Y₁ ⊗ M ⟶ M ⊗ X₁} {u₂ : Y₂ ⊗ M ⟶ M ⊗ X₂}

/-- **Adjoints correspond** across unitary dictionaries. -/
theorem Rel.adjoint {g : Y₁ ⟶ Y₂} {f : X₁ ⟶ X₂} (h₁ : Unitary d u₁) (h₂ : Unitary d u₂)
    (h : Rel u₁ u₂ g f) : Rel u₂ u₁ (d.adjoint g) (d.adjoint f) := by
  unfold Rel at *
  have ha := congrArg d.adjoint h
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight] at ha
  calc (d.adjoint g ▷ M) ≫ u₁ = u₂ ≫ (d.adjoint u₂ ≫ (d.adjoint g ▷ M)) ≫ u₁ := by
        simp only [Category.assoc]; rw [reassoc_of% h₂.1]
    _ = u₂ ≫ (M ◁ d.adjoint f) ≫ (d.adjoint u₁ ≫ u₁) := by rw [ha, Category.assoc]
    _ = u₂ ≫ (M ◁ d.adjoint f) := by rw [h₁.2, Category.comp_id]

/-- **The corresponding map is unique** when `1_M ⊗ -` is injective and `u₁` is unitary. -/
theorem Rel.unique {g : Y₁ ⟶ Y₂} {f f' : X₁ ⟶ X₂} (h₁ : Unitary d u₁)
    (inj : ∀ {X Y : C} {a b : X ⟶ Y}, M ◁ a = M ◁ b → a = b)
    (h : Rel u₁ u₂ g f) (h' : Rel u₁ u₂ g f') : f = f' := by
  unfold Rel at *
  apply inj
  have e : u₁ ≫ (M ◁ f) = u₁ ≫ (M ◁ f') := by rw [← h, ← h']
  calc M ◁ f = d.adjoint u₁ ≫ u₁ ≫ (M ◁ f) := by
        rw [← Category.assoc, h₁.2, Category.id_comp]
    _ = M ◁ f' := by rw [e, ← Category.assoc, h₁.2, Category.id_comp]

/-- Two `D`-side maps that agree have the same corresponding map. -/
theorem Rel.eq_of_eq {g g' : Y₁ ⟶ Y₂} {f f' : X₁ ⟶ X₂} (h₁ : Unitary d u₁)
    (inj : ∀ {X Y : C} {a b : X ⟶ Y}, M ◁ a = M ◁ b → a = b)
    (h : Rel u₁ u₂ g f) (h' : Rel u₁ u₂ g' f') (e : g = g') : f = f' := by
  subst e; exact Rel.unique h₁ inj h h'

end

/-- The unit Morita dictionary is unitary. -/
theorem unitDict_unitary : Unitary d (unitDict M) := by
  have r : d.adjoint (ρ_ M).inv = (ρ_ M).hom := by
    rw [← d.adjoint_rightUnitor, d.adjoint_adjoint]
  unfold Unitary unitDict
  simp only [d.adjoint_comp, d.adjoint_leftUnitor, r]
  constructor <;> simp

/-- The adjoint of a tensor of Morita dictionaries, through associators. -/
theorem tens_adjoint {Y X Y' X' : C} (u₁ : Y ⊗ M ⟶ M ⊗ X) (u₂ : Y' ⊗ M ⟶ M ⊗ X') :
    d.adjoint (tens u₁ u₂) = (α_ M X X').inv ≫ (d.adjoint u₁ ▷ X') ≫ (α_ Y M X').hom ≫
      (Y ◁ d.adjoint u₂) ≫ (α_ Y Y' M).inv := by
  unfold tens
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator,
    adjoint_associator_inv, Category.assoc]

/-- The tensor product of two unitary Morita dictionaries is unitary. -/
theorem tens_unitary {Y X Y' X' : C} {u₁ : Y ⊗ M ⟶ M ⊗ X} {u₂ : Y' ⊗ M ⟶ M ⊗ X'}
    (h₁ : Unitary d u₁) (h₂ : Unitary d u₂) : Unitary d (tens u₁ u₂) := by
  have a1 : (u₁ ▷ X') ≫ (d.adjoint u₁ ▷ X') = 𝟙 _ := by
    rw [← MonoidalCategory.comp_whiskerRight, h₁.1, MonoidalCategory.id_whiskerRight]
  have a2 : (Y ◁ u₂) ≫ (Y ◁ d.adjoint u₂) = 𝟙 _ := by
    rw [← MonoidalCategory.whiskerLeft_comp, h₂.1, MonoidalCategory.whiskerLeft_id]
  have b1 : (d.adjoint u₁ ▷ X') ≫ (u₁ ▷ X') = 𝟙 _ := by
    rw [← MonoidalCategory.comp_whiskerRight, h₁.2, MonoidalCategory.id_whiskerRight]
  have b2 : (Y ◁ d.adjoint u₂) ≫ (Y ◁ u₂) = 𝟙 _ := by
    rw [← MonoidalCategory.whiskerLeft_comp, h₂.2, MonoidalCategory.whiskerLeft_id]
  unfold Unitary
  rw [tens_adjoint]
  unfold tens
  constructor
  · simp only [Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% a1, Iso.inv_hom_id_assoc,
      reassoc_of% a2, Iso.hom_inv_id]
  · simp only [Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% b1, Iso.hom_inv_id_assoc,
      reassoc_of% b2, Iso.inv_hom_id]

end MoritaDict

end SymPlGH.Evaluation.Odd.Chains
