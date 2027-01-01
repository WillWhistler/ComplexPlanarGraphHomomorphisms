module

public import SymPlGH.Evaluation.Odd.Record.Cut.CutJPartialTrace
public import SymPlGH.Evaluation.Odd.Chains.PtReadPairTrace

/-!
# The partial trace through two cups side by side, carried by an inclusion (Lemma 15.17)

Lemma 15.17 (the positive partial trace of the projection onto `J`), Lemma 15.16 (the probes
realized isometrically in their wire twin).

* `pairPartialTrace_eq_sideCups`: the partial trace is the unitor of the unit followed by `sideCupsBody`; the pair of
  units likewise (`unitPair_eq_sideUnits`), so an identity `z = κ (η ⊗ η)` of partial traces is the identity
  `sideCupsBody c m E = κ sideUnits η` (`sideCupsBody_eq_of_pairPartialTrace`);
* `pairPartialTrace_transport`: **an inclusion `ι` carrying the cup, intertwining the products and the maps `E`
  carries the partial trace**: `pairPartialTrace (c (ι ⊗ ι)) m' E' = pairPartialTrace c m E (ι ⊗ ι)` when
  `(ι ⊗ ι) m' = m ι` and `(ι ⊗ ι) E' = E (ι ⊗ ι)`;
* `pairPartialTrace_smul_mul`: the partial trace is quadratic in the product.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Chains

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The partial trace through two cups side by side is the unitor of the unit followed by `sideCupsBody`. -/
theorem pairPartialTrace_eq_sideCups {X : C} (c : 𝟙_ C ⟶ X ⊗ X) (m : X ⊗ X ⟶ X) (E : X ⊗ X ⟶ X ⊗ X) :
    pairPartialTrace c m E = (λ_ (𝟙_ C)).inv ≫ sideCupsBody c m E := by
  rw [pairPartialTrace, sideCupsBody, MonoidalCategory.tensorHom_def c c, MonoidalCategory.tensor_whiskerLeft,
    MonoidalCategory.tensorHom_def m m]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_comp]

/-- The pair of units is the unitor of the unit followed by `sideUnits`. -/
theorem unitPair_eq_sideUnits {X : C} (η : 𝟙_ C ⟶ X) : (λ_ (𝟙_ C)).inv ≫ (η ⊗ₘ η) = (λ_ (𝟙_ C)).inv ≫ sideUnits η := by
  rw [sideUnits, MonoidalCategory.tensorHom_def]

/-- `(f ⊗ g) ≫ (A' ◁ h) = f ⊗ (g ≫ h)`. -/
theorem tensorHom_comp_whiskerLeft_merge {A B A' B' B'' : C} (f : A ⟶ A') (g : B ⟶ B') (h : B' ⟶ B'') :
    (f ⊗ₘ g) ≫ (A' ◁ h) = f ⊗ₘ (g ≫ h) := by
  rw [← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id]

/-- `(A ◁ h) ≫ (f ⊗ g) = f ⊗ (h ≫ g)`. -/
theorem whiskerLeft_comp_tensorHom_merge {A B A' B' B'' : C} (h : B ⟶ B') (f : A ⟶ A') (g : B' ⟶ B'') :
    (A ◁ h) ≫ (f ⊗ₘ g) = f ⊗ₘ (h ≫ g) := by
  rw [← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp]

/-- `(f ⊗ g) ≫ (h ▷ B') = (f ≫ h) ⊗ g`. -/
theorem tensorHom_comp_whiskerRight_merge {A B A' B' A'' : C} (f : A ⟶ A') (g : B ⟶ B') (h : A' ⟶ A'') :
    (f ⊗ₘ g) ≫ (h ▷ B') = (f ≫ h) ⊗ₘ g := by
  rw [← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id]

/-- `(h ▷ B) ≫ (f ⊗ g) = (h ≫ f) ⊗ g`. -/
theorem whiskerRight_comp_tensorHom_merge {A B A' A'' B' : C} (h : A ⟶ A') (f : A' ⟶ A'') (g : B ⟶ B') :
    (h ▷ B) ≫ (f ⊗ₘ g) = (h ≫ f) ⊗ₘ g := by
  rw [← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp]

/-- **An inclusion carrying the cup and intertwining the products and the maps carries the partial trace**
(Section 15). -/
theorem pairPartialTrace_transport {A B : C} (ι : A ⟶ B) (c : 𝟙_ C ⟶ A ⊗ A) (m : A ⊗ A ⟶ A) (E : A ⊗ A ⟶ A ⊗ A)
    (m' : B ⊗ B ⟶ B) (E' : B ⊗ B ⟶ B ⊗ B) (hm : (ι ⊗ₘ ι) ≫ m' = m ≫ ι)
    (hE : (ι ⊗ₘ ι) ≫ E' = E ≫ (ι ⊗ₘ ι)) :
    pairPartialTrace (c ≫ (ι ⊗ₘ ι)) m' E' = pairPartialTrace c m E ≫ (ι ⊗ₘ ι) := by
  have s1 : (c ≫ (ι ⊗ₘ ι)) ⊗ₘ (c ≫ (ι ⊗ₘ ι)) = (c ⊗ₘ c) ≫ ((ι ⊗ₘ ι) ⊗ₘ (ι ⊗ₘ ι)) :=
    (MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _).symm
  have s2 : ((ι ⊗ₘ ι) ⊗ₘ (ι ⊗ₘ ι)) ≫ (α_ B B (B ⊗ B)).hom = (α_ A A (A ⊗ A)).hom ≫ (ι ⊗ₘ (ι ⊗ₘ (ι ⊗ₘ ι))) :=
    MonoidalCategory.associator_naturality _ _ _
  have s3 : (ι ⊗ₘ (ι ⊗ₘ (ι ⊗ₘ ι))) ≫ (B ◁ (α_ B B B).inv) =
      (A ◁ (α_ A A A).inv) ≫ (ι ⊗ₘ ((ι ⊗ₘ ι) ⊗ₘ ι)) := by
    rw [tensorHom_comp_whiskerLeft_merge, MonoidalCategory.associator_inv_naturality, whiskerLeft_comp_tensorHom_merge]
  have s4 : (ι ⊗ₘ ((ι ⊗ₘ ι) ⊗ₘ ι)) ≫ (B ◁ (E' ▷ B)) = (A ◁ (E ▷ A)) ≫ (ι ⊗ₘ ((ι ⊗ₘ ι) ⊗ₘ ι)) := by
    rw [tensorHom_comp_whiskerLeft_merge, tensorHom_comp_whiskerRight_merge, hE, ← whiskerRight_comp_tensorHom_merge,
      whiskerLeft_comp_tensorHom_merge]
  have s5 : (ι ⊗ₘ ((ι ⊗ₘ ι) ⊗ₘ ι)) ≫ (B ◁ (α_ B B B).hom) =
      (A ◁ (α_ A A A).hom) ≫ (ι ⊗ₘ (ι ⊗ₘ (ι ⊗ₘ ι))) := by
    rw [tensorHom_comp_whiskerLeft_merge, MonoidalCategory.associator_naturality, whiskerLeft_comp_tensorHom_merge]
  have s6 : (ι ⊗ₘ (ι ⊗ₘ (ι ⊗ₘ ι))) ≫ (α_ B B (B ⊗ B)).inv = (α_ A A (A ⊗ A)).inv ≫ ((ι ⊗ₘ ι) ⊗ₘ (ι ⊗ₘ ι)) :=
    MonoidalCategory.associator_inv_naturality _ _ _
  have s7 : ((ι ⊗ₘ ι) ⊗ₘ (ι ⊗ₘ ι)) ≫ (m' ⊗ₘ m') = (m ⊗ₘ m) ≫ (ι ⊗ₘ ι) := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, hm, ← MonoidalCategory.tensorHom_comp_tensorHom]
  unfold pairPartialTrace
  simp only [s1, Category.assoc, reassoc_of% s2, reassoc_of% s3, reassoc_of% s4, reassoc_of% s5, reassoc_of% s6, s7]

section Linear

variable [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- The partial trace is quadratic in the product. -/
theorem pairPartialTrace_smul_mul {X : C} (c : 𝟙_ C ⟶ X ⊗ X) (m : X ⊗ X ⟶ X) (E : X ⊗ X ⟶ X ⊗ X) (s : ℂ) :
    pairPartialTrace c (s • m) E = (s * s) • pairPartialTrace c m E := by
  unfold pairPartialTrace
  rw [MonoidalCategory.tensorHom_def (s • m) (s • m), MonoidalCategory.tensorHom_def m m,
    MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]
  simp only [Linear.comp_smul, smul_smul]

/-- **An identity of partial traces `z = κ (η ⊗ η)` is the identity `sideCupsBody c m E = κ sideUnits η`.** -/
theorem sideCupsBody_eq_of_pairPartialTrace {X : C} (c : 𝟙_ C ⟶ X ⊗ X) (m : X ⊗ X ⟶ X) (E : X ⊗ X ⟶ X ⊗ X)
    (η : 𝟙_ C ⟶ X) (κ : ℂ) (h : pairPartialTrace c m E = κ • ((λ_ (𝟙_ C)).inv ≫ (η ⊗ₘ η))) :
    sideCupsBody c m E = κ • sideUnits η := by
  rw [pairPartialTrace_eq_sideCups, unitPair_eq_sideUnits, ← Linear.comp_smul] at h
  exact (cancel_epi _).1 h

/-- **The partial trace carried by an inclusion, with the unit pair**: if `(ι ⊗ ι) m' = (s m) ι`, `(ι ⊗ ι) E' =
E (ι ⊗ ι)` and the partial trace of `E` is `κ (u ⊗ u)`, then `sideCupsBody (c (ι ⊗ ι)) m' E' = s² κ sideUnits (u ι)`. -/
theorem sideCupsBody_transport_unit {A B : C} (ι : A ⟶ B) (c : 𝟙_ C ⟶ A ⊗ A) (m : A ⊗ A ⟶ A) (E : A ⊗ A ⟶ A ⊗ A)
    (m' : B ⊗ B ⟶ B) (E' : B ⊗ B ⟶ B ⊗ B) (s κ : ℂ) (u : 𝟙_ C ⟶ A) (hm : (ι ⊗ₘ ι) ≫ m' = (s • m) ≫ ι)
    (hE : (ι ⊗ₘ ι) ≫ E' = E ≫ (ι ⊗ₘ ι)) (h : pairPartialTrace c m E = κ • ((λ_ (𝟙_ C)).inv ≫ (u ⊗ₘ u))) :
    sideCupsBody (c ≫ (ι ⊗ₘ ι)) m' E' = (s * s * κ) • sideUnits (u ≫ ι) := by
  apply sideCupsBody_eq_of_pairPartialTrace
  rw [pairPartialTrace_transport ι c (s • m) E m' E' hm hE, pairPartialTrace_smul_mul, h, smul_smul,
    Linear.smul_comp, Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom]

end Linear

/-- An inclusion followed by its retraction on both letters is absorbed: `(ι ⊗ ι) ((ι' ⊗ ι') M g) = M g`. -/
theorem incl_conj_comp {A B Z W : C} (ι : A ⟶ B) (ι' : B ⟶ A) (h : ι ≫ ι' = 𝟙 A) (M : A ⊗ A ⟶ Z) (g : Z ⟶ W) :
    (ι ⊗ₘ ι) ≫ ((ι' ⊗ₘ ι') ≫ M ≫ g) = M ≫ g := by
  rw [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, h, MonoidalCategory.id_tensorHom_id,
    Category.id_comp]

/-- A map through an inclusion lies in the range `ι' ι`. -/
theorem incl_comp_range {A B Z : C} (ι : A ⟶ B) (ι' : B ⟶ A) (h : ι ≫ ι' = 𝟙 A) (u : Z ⟶ A) :
    (u ≫ ι) ≫ (ι' ≫ ι) = u ≫ ι := by
  rw [Category.assoc, ← Category.assoc ι, h, Category.id_comp]

/-- A map through an inclusion on both letters lies in the range `ι' ι` on both letters. -/
theorem incl_tensor_range {A B Z : C} (ι : A ⟶ B) (ι' : B ⟶ A) (h : ι ≫ ι' = 𝟙 A) (c : Z ⟶ A ⊗ A) :
    (c ≫ (ι ⊗ₘ ι)) ≫ ((ι' ≫ ι) ⊗ₘ (ι' ≫ ι)) = c ≫ (ι ⊗ₘ ι) := by
  rw [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, ← Category.assoc ι, h, Category.id_comp]

end SymPlGH.Evaluation.Odd.Fine
