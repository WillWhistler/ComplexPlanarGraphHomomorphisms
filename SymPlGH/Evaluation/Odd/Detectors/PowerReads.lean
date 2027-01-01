module

public import SymPlGH.Evaluation.Odd.Detectors.PaddingReads
public import SymPlGH.Decision.Spaces.Pair.RangeIsometry

/-!
# Readings of the padded presentations of the powers of a probe (Lemma 15.16)

Lemma 15.16 (the projection induced by `P_B` on the word
in `P`; the padding: the free presentations through the pads), for the powers `Pⁿ = P ⊗ (⋯ ⊗ (P ⊗ 𝟙))`
of `PaddingPresentations.power`.

* `readsL_of_presL`, `readsR_of_presR`: readings transfer along an isomorphism of probes `u` and an
  isomorphism of coordinates `v` compatible with the presentations (`ReadsL Pr φ Φ` gives
  `ReadsL Pr' (u φ u⁻¹) (v Φ v⁻¹)`);
* `tensor_unit_presL_hom`, `tensor_unit_presR_hom`: the presentations of `X ⊗ 𝟙` are those of `X`
  through the right unitors; `tensor_tensor_unit_presL_hom`, `tensor_tensor_unit_presR_hom`: those of
  `X₁ ⊗ (X₂ ⊗ 𝟙)` are those of `X₁ ⊗ X₂` through the right unitor of `X₂`;
* `readsL_tensor_unit`, `readsR_tensor_unit`, `readsL_tensor_tensor_unit`, `readsR_tensor_tensor_unit`:
  **the readings of `P` and of `P ⊗ P` give those of the powers `P¹` and `P²`;**
* `liftOfReads`: **the padded presentations of a lift** (Lemma 15.16: each presentation is restricted by inserting
  `i` and then the adjoint coordinate inclusion) from readings of its projection by a coordinate
  projection, through an isometry onto the range of the coordinate projection.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Frames SymPlGH.NeutralReconstruction
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Structure
open scoped Matrix

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

namespace PaddingPresentations

variable {κ : PadCoordReading d} {M H : C}

/-- **Readings transfer along isomorphisms of probes** compatible with the left presentations. -/
theorem readsL_of_presL {X X' : C} {Pr : PaddingPresentations κ M H X} {Pr' : PaddingPresentations κ M H X'}
    (u : X' ≅ X) (v : Pr'.Xo ≅ Pr.Xo)
    (hpres : ∀ A, (Pr'.presL A).hom = κ.map ((M ◁ (u.hom ▷ A)) ▷ H) ≫ (Pr.presL A).hom ≫ (v.inv ▷ _))
    {φ : X ⟶ X} {Φ : Pr.Xo ⟶ Pr.Xo} (h : Pr.ReadsL φ Φ) :
    Pr'.ReadsL (u.hom ≫ φ ≫ u.inv) (v.hom ≫ Φ ≫ v.inv) := by
  intro A
  have hA : κ.map ((M ◁ (φ ▷ A)) ▷ H) ≫ (Pr.presL A).hom = (Pr.presL A).hom ≫ (Φ ▷ _) := by
    rw [h A]; simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have e1 : κ.map ((M ◁ ((u.hom ≫ φ ≫ u.inv) ▷ A)) ▷ H) = κ.map ((M ◁ (u.hom ▷ A)) ▷ H) ≫
      κ.map ((M ◁ (φ ▷ A)) ▷ H) ≫ κ.map ((M ◁ (u.inv ▷ A)) ▷ H) := by
    rw [κ.map_pad_comp, κ.map_pad_comp, comp_whiskerRight, comp_whiskerRight]
  have hc : κ.map ((M ◁ (u.inv ▷ A)) ▷ H) ≫ κ.map ((M ◁ (u.hom ▷ A)) ▷ H) = 𝟙 _ := by
    rw [κ.map_pad_comp, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight,
      MonoidalCategory.whiskerLeft_id, id_whiskerRight, κ.map_id]
  rw [← Category.assoc (Pr'.presL A).hom, Iso.eq_comp_inv, hpres, e1]
  simp only [Category.assoc, comp_whiskerRight, inv_hom_whiskerRight_assoc]
  rw [reassoc_of% hc, reassoc_of% hA]

/-- The left presentation of `X ⊗ 𝟙` is that of `X` through the right unitors. -/
theorem tensor_unit_presL_hom {X : C} (Pr : PaddingPresentations κ M H X)
    (lc : ∀ {A B : C} {f g : A ⟶ B}, M ◁ f = M ◁ g → f = g)
    (rc : ∀ {A B : C} {f g : A ⟶ B}, f ▷ H = g ▷ H → f = g) (A : C) :
    ((tensor Pr (unit (κ := κ) lc rc)).presL A).hom =
      κ.map ((M ◁ ((ρ_ X).hom ▷ A)) ▷ H) ≫ (Pr.presL A).hom ≫ ((ρ_ Pr.Xo).inv ▷ _) := by
  have nat' : (Pr.presL (𝟙_ C ⊗ A)).hom ≫ (Pr.Xo ◁ κ.map ((M ◁ (λ_ A).hom) ▷ H)) =
      κ.map ((M ◁ (X ◁ (λ_ A).hom)) ▷ H) ≫ (Pr.presL A).hom := by
    rw [Pr.presL_natural]; simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  simp only [tensor, unit, Iso.trans_hom, Iso.symm_hom, PadCoordReading.mapIso_hom, whiskerLeftIso_hom,
    padIso, whiskerRightIso_hom, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% nat', κ.map_pad_comp_assoc, triangle, triangle_assoc_comp_left_inv]

/-- The left presentation of `X₁ ⊗ (X₂ ⊗ 𝟙)` is that of `X₁ ⊗ X₂` through the right unitor of `X₂`. -/
theorem tensor_tensor_unit_presL_hom {X₁ X₂ : C} (P₁ : PaddingPresentations κ M H X₁)
    (P₂ : PaddingPresentations κ M H X₂)
    (lc : ∀ {A B : C} {f g : A ⟶ B}, M ◁ f = M ◁ g → f = g)
    (rc : ∀ {A B : C} {f g : A ⟶ B}, f ▷ H = g ▷ H → f = g) (A : C) :
    ((tensor P₁ (tensor P₂ (unit (κ := κ) lc rc))).presL A).hom =
      κ.map ((M ◁ ((X₁ ◁ (ρ_ X₂).hom) ▷ A)) ▷ H) ≫ ((tensor P₁ P₂).presL A).hom ≫
        ((P₁.Xo ◁ (ρ_ P₂.Xo).inv) ▷ _) := by
  have nat₁ : (P₁.presL ((X₂ ⊗ 𝟙_ C) ⊗ A)).hom ≫ (P₁.Xo ◁ κ.map ((M ◁ ((ρ_ X₂).hom ▷ A)) ▷ H)) =
      κ.map ((M ◁ (X₁ ◁ ((ρ_ X₂).hom ▷ A))) ▷ H) ≫ (P₁.presL (X₂ ⊗ A)).hom := by
    rw [P₁.presL_natural]; simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have nat₂ : (P₁.Xo ◁ (P₂.presL (𝟙_ C ⊗ A)).hom) ≫ (P₁.Xo ◁ (P₂.Xo ◁ κ.map ((M ◁ (λ_ A).hom) ▷ H))) =
      (P₁.Xo ◁ κ.map ((M ◁ (X₂ ◁ (λ_ A).hom)) ▷ H)) ≫ (P₁.Xo ◁ (P₂.presL A).hom) := by
    rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp, P₂.presL_natural]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have tri : P₁.Xo ◁ κ.map ((M ◁ (α_ X₂ (𝟙_ C) A).hom) ▷ H) ≫
      P₁.Xo ◁ κ.map ((M ◁ (X₂ ◁ (λ_ A).hom)) ▷ H) = P₁.Xo ◁ κ.map ((M ◁ ((ρ_ X₂).hom ▷ A)) ▷ H) := by
    rw [← MonoidalCategory.whiskerLeft_comp, κ.map_pad_comp, triangle]
  have asc : κ.map ((M ◁ (α_ X₁ (X₂ ⊗ 𝟙_ C) A).hom) ▷ H) ≫ κ.map ((M ◁ (X₁ ◁ ((ρ_ X₂).hom ▷ A))) ▷ H) =
      κ.map ((M ◁ ((X₁ ◁ (ρ_ X₂).hom) ▷ A)) ▷ H) ≫ κ.map ((M ◁ (α_ X₁ X₂ A).hom) ▷ H) := by
    rw [κ.map_pad_comp, κ.map_pad_comp, associator_naturality_middle]
  simp only [tensor, unit, Iso.trans_hom, Iso.symm_hom, PadCoordReading.mapIso_hom, whiskerLeftIso_hom,
    padIso, whiskerRightIso_hom, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% nat₂, reassoc_of% tri, reassoc_of% nat₁, reassoc_of% asc]
  monoidal

/-- **The presentations of `X ⊗ 𝟙` read `ρ φ ρ⁻¹` as `ρ Φ ρ⁻¹`.** -/
theorem readsL_tensor_unit {X : C} {Pr : PaddingPresentations κ M H X}
    (lc : ∀ {A B : C} {f g : A ⟶ B}, M ◁ f = M ◁ g → f = g)
    (rc : ∀ {A B : C} {f g : A ⟶ B}, f ▷ H = g ▷ H → f = g) {φ : X ⟶ X} {Φ : Pr.Xo ⟶ Pr.Xo}
    (h : Pr.ReadsL φ Φ) :
    (tensor Pr (unit (κ := κ) lc rc)).ReadsL ((ρ_ X).hom ≫ φ ≫ (ρ_ X).inv)
      ((ρ_ Pr.Xo).hom ≫ Φ ≫ (ρ_ Pr.Xo).inv) := by
  have hp := tensor_unit_presL_hom Pr lc rc
  exact readsL_of_presL (Pr := Pr) (Pr' := tensor Pr (unit (κ := κ) lc rc)) (ρ_ X) (ρ_ Pr.Xo) hp h

/-- **The presentations of `X₁ ⊗ (X₂ ⊗ 𝟙)` read the readings of `X₁ ⊗ X₂` through the right unitor.** -/
theorem readsL_tensor_tensor_unit {X₁ X₂ : C} {P₁ : PaddingPresentations κ M H X₁}
    {P₂ : PaddingPresentations κ M H X₂}
    (lc : ∀ {A B : C} {f g : A ⟶ B}, M ◁ f = M ◁ g → f = g)
    (rc : ∀ {A B : C} {f g : A ⟶ B}, f ▷ H = g ▷ H → f = g) {φ : X₁ ⊗ X₂ ⟶ X₁ ⊗ X₂}
    {Φ : P₁.Xo ⊗ P₂.Xo ⟶ P₁.Xo ⊗ P₂.Xo} (h : (tensor P₁ P₂).ReadsL φ Φ) :
    (tensor P₁ (tensor P₂ (unit (κ := κ) lc rc))).ReadsL ((X₁ ◁ (ρ_ X₂).hom) ≫ φ ≫ (X₁ ◁ (ρ_ X₂).inv))
      ((P₁.Xo ◁ (ρ_ P₂.Xo).hom) ≫ Φ ≫ (P₁.Xo ◁ (ρ_ P₂.Xo).inv)) := by
  have hp := tensor_tensor_unit_presL_hom P₁ P₂ lc rc
  exact readsL_of_presL (Pr := tensor P₁ P₂) (Pr' := tensor P₁ (tensor P₂ (unit (κ := κ) lc rc)))
    (whiskerLeftIso X₁ (ρ_ X₂)) (whiskerLeftIso P₁.Xo (ρ_ P₂.Xo)) hp h

/-- **Readings transfer along isomorphisms of probes** compatible with the right presentations. -/
theorem readsR_of_presR {X X' : C} {Pr : PaddingPresentations κ M H X} {Pr' : PaddingPresentations κ M H X'}
    (u : X' ≅ X) (v : Pr'.Xo ≅ Pr.Xo)
    (hpres : ∀ A, (Pr'.presR A).hom = κ.map ((M ◁ (A ◁ u.hom)) ▷ H) ≫ (Pr.presR A).hom ≫ (_ ◁ v.inv))
    {φ : X ⟶ X} {Φ : Pr.Xo ⟶ Pr.Xo} (h : Pr.ReadsR φ Φ) :
    Pr'.ReadsR (u.hom ≫ φ ≫ u.inv) (v.hom ≫ Φ ≫ v.inv) := by
  intro A
  have hA : κ.map ((M ◁ (A ◁ φ)) ▷ H) ≫ (Pr.presR A).hom = (Pr.presR A).hom ≫ (_ ◁ Φ) := by
    rw [h A]; simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have e1 : κ.map ((M ◁ (A ◁ (u.hom ≫ φ ≫ u.inv))) ▷ H) = κ.map ((M ◁ (A ◁ u.hom)) ▷ H) ≫
      κ.map ((M ◁ (A ◁ φ)) ▷ H) ≫ κ.map ((M ◁ (A ◁ u.inv)) ▷ H) := by
    rw [κ.map_pad_comp, κ.map_pad_comp]
    simp only [MonoidalCategory.whiskerLeft_comp]
  have hc : κ.map ((M ◁ (A ◁ u.inv)) ▷ H) ≫ κ.map ((M ◁ (A ◁ u.hom)) ▷ H) = 𝟙 _ := by
    rw [κ.map_pad_comp, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
      MonoidalCategory.whiskerLeft_id, id_whiskerRight, κ.map_id]
  rw [← Category.assoc (Pr'.presR A).hom, Iso.eq_comp_inv, hpres, e1]
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp, whiskerLeft_inv_hom_assoc]
  rw [reassoc_of% hc, reassoc_of% hA]

/-- The right presentation of `X ⊗ 𝟙` is that of `X` through the right unitors. -/
theorem tensor_unit_presR_hom {X : C} (Pr : PaddingPresentations κ M H X)
    (lc : ∀ {A B : C} {f g : A ⟶ B}, M ◁ f = M ◁ g → f = g)
    (rc : ∀ {A B : C} {f g : A ⟶ B}, f ▷ H = g ▷ H → f = g) (A : C) :
    ((tensor Pr (unit (κ := κ) lc rc)).presR A).hom =
      κ.map ((M ◁ (A ◁ (ρ_ X).hom)) ▷ H) ≫ (Pr.presR A).hom ≫ (_ ◁ (ρ_ Pr.Xo).inv) := by
  have hc : (α_ A X (𝟙_ C)).inv ≫ (ρ_ (A ⊗ X)).hom = A ◁ (ρ_ X).hom := by monoidal
  simp only [tensor, unit, Iso.trans_hom, Iso.symm_hom, PadCoordReading.mapIso_hom, whiskerRightIso_hom,
    padIso, whiskerLeftIso_hom, Category.assoc]
  rw [κ.map_pad_comp_assoc, hc]
  monoidal

/-- The right presentation of `X₁ ⊗ (X₂ ⊗ 𝟙)` is that of `X₁ ⊗ X₂` through the right unitor of `X₂`. -/
theorem tensor_tensor_unit_presR_hom {X₁ X₂ : C} (P₁ : PaddingPresentations κ M H X₁)
    (P₂ : PaddingPresentations κ M H X₂)
    (lc : ∀ {A B : C} {f g : A ⟶ B}, M ◁ f = M ◁ g → f = g)
    (rc : ∀ {A B : C} {f g : A ⟶ B}, f ▷ H = g ▷ H → f = g) (A : C) :
    ((tensor P₁ (tensor P₂ (unit (κ := κ) lc rc))).presR A).hom =
      κ.map ((M ◁ (A ◁ (X₁ ◁ (ρ_ X₂).hom))) ▷ H) ≫ ((tensor P₁ P₂).presR A).hom ≫
        (_ ◁ (P₁.Xo ◁ (ρ_ P₂.Xo).inv)) := by
  have hc : ((α_ A X₁ (X₂ ⊗ 𝟙_ C)).inv ≫ (α_ (A ⊗ X₁) X₂ (𝟙_ C)).inv) ≫ (ρ_ ((A ⊗ X₁) ⊗ X₂)).hom =
      (A ◁ (X₁ ◁ (ρ_ X₂).hom)) ≫ (α_ A X₁ X₂).inv := by monoidal
  simp only [tensor, unit, Iso.trans_hom, Iso.symm_hom, PadCoordReading.mapIso_hom, whiskerRightIso_hom,
    padIso, whiskerLeftIso_hom, Category.assoc]
  rw [κ.map_pad_comp_assoc, κ.map_pad_comp_assoc, hc, ← κ.map_pad_comp_assoc]
  monoidal

/-- **The right presentations of `X ⊗ 𝟙` read `ρ φ ρ⁻¹` as `ρ Φ ρ⁻¹`.** -/
theorem readsR_tensor_unit {X : C} {Pr : PaddingPresentations κ M H X}
    (lc : ∀ {A B : C} {f g : A ⟶ B}, M ◁ f = M ◁ g → f = g)
    (rc : ∀ {A B : C} {f g : A ⟶ B}, f ▷ H = g ▷ H → f = g) {φ : X ⟶ X} {Φ : Pr.Xo ⟶ Pr.Xo}
    (h : Pr.ReadsR φ Φ) :
    (tensor Pr (unit (κ := κ) lc rc)).ReadsR ((ρ_ X).hom ≫ φ ≫ (ρ_ X).inv)
      ((ρ_ Pr.Xo).hom ≫ Φ ≫ (ρ_ Pr.Xo).inv) := by
  have hp := tensor_unit_presR_hom Pr lc rc
  exact readsR_of_presR (Pr := Pr) (Pr' := tensor Pr (unit (κ := κ) lc rc)) (ρ_ X) (ρ_ Pr.Xo) hp h

/-- **The right presentations of `X₁ ⊗ (X₂ ⊗ 𝟙)` read the readings of `X₁ ⊗ X₂` through the right
unitor.** -/
theorem readsR_tensor_tensor_unit {X₁ X₂ : C} {P₁ : PaddingPresentations κ M H X₁}
    {P₂ : PaddingPresentations κ M H X₂}
    (lc : ∀ {A B : C} {f g : A ⟶ B}, M ◁ f = M ◁ g → f = g)
    (rc : ∀ {A B : C} {f g : A ⟶ B}, f ▷ H = g ▷ H → f = g) {φ : X₁ ⊗ X₂ ⟶ X₁ ⊗ X₂}
    {Φ : P₁.Xo ⊗ P₂.Xo ⟶ P₁.Xo ⊗ P₂.Xo} (h : (tensor P₁ P₂).ReadsR φ Φ) :
    (tensor P₁ (tensor P₂ (unit (κ := κ) lc rc))).ReadsR ((X₁ ◁ (ρ_ X₂).hom) ≫ φ ≫ (X₁ ◁ (ρ_ X₂).inv))
      ((P₁.Xo ◁ (ρ_ P₂.Xo).hom) ≫ Φ ≫ (P₁.Xo ◁ (ρ_ P₂.Xo).inv)) := by
  have hp := tensor_tensor_unit_presR_hom P₁ P₂ lc rc
  exact readsR_of_presR (Pr := tensor P₁ P₂) (Pr' := tensor P₁ (tensor P₂ (unit (κ := κ) lc rc)))
    (whiskerLeftIso X₁ (ρ_ X₂)) (whiskerLeftIso P₁.Xo (ρ_ P₂.Xo)) hp h

end PaddingPresentations

end SymPlGH.Evaluation.Odd.Detectors
