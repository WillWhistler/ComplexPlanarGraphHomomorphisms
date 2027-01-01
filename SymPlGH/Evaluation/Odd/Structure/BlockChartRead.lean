module

public import SymPlGH.Evaluation.Odd.Structure.BlockChartMirror

/-!
# The mirror of a chart from its mirror through a projection, in the form of a reading (Lemma 15.17)

See Lemma 15.17.

A reading of maps of words sends the identity of a word carrying a projection to the projection `E`, so the reading of
`(ψ† ▷ B) ≫ c_B` is `(F† ⊗ E) ≫ c_X`. When the cap `c_X` is the cap of `X` cut by `E` on both legs, `E` is its own
mate, and `c_X` and the cap of `Y` are bent equally by `F`, the map `F` is the adjoint of its own mate
(`mateAdjoint_self_of_read`). A chart which is its own mirror for the caps `c` stays so after a real nonzero scale
(`mirror_of_smul`) and after a unitary of its target, for the cap transported by the unitary (`mirror_comp_unitary`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] (d : MonoidalDagger C)

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- **A map is the adjoint of its own mate when its reading bends the caps equally**: for self-pairings `X X` and
`Y Y`, a self-adjoint idempotent `E` of `X` which is its own mate, and a map `F` with `E ≫ F = F` such that
`(F† ⊗ E) ≫ (E ⊗ E) ≫ ε_X = (Y ◁ F) ≫ ε_Y`. -/
theorem mateAdjoint_self_of_read {X Y : C} (pX : ExactPairing X X) (pY : ExactPairing Y Y) (F : X ⟶ Y)
    (E : X ⟶ X) (hFE : E ≫ F = F) (hEa : d.adjoint E = E) (hEE : E ≫ E = E)
    (hEt : (E ▷ X) ≫ pX.evaluation' = (X ◁ E) ≫ pX.evaluation')
    (hR : (d.adjoint F ⊗ₘ E) ≫ (E ⊗ₘ E) ≫ pX.evaluation' = (Y ◁ F) ≫ pY.evaluation') :
    mateAdjoint d pX pY F = F := by
  have k : (X ◁ E) ≫ (E ▷ X) ≫ (X ◁ E) ≫ pX.evaluation' = (E ▷ X) ≫ (X ◁ E) ≫ pX.evaluation' := by
    rw [whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hEE]
  refine mateAdjoint_self_of_projCap d pX pY F E ((E ▷ X) ≫ (X ◁ E) ≫ pX.evaluation') hFE hEa hEE hEt rfl ?_
  rw [← hR, MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def]
  simp only [Category.assoc]
  rw [k]

/-- **A chart which is its own mirror for the caps stays so after a nonzero real scale.** -/
theorem mirror_of_smul {B Z : C} (G : B ⟶ Z) (cB : B ⊗ B ⟶ 𝟙_ C) (cZ : Z ⊗ Z ⟶ 𝟙_ C) {k : ℂ} (hk : k ≠ 0)
    (hr : (starRingEnd ℂ) k = k)
    (h : (d.adjoint (k • G) ▷ B) ≫ cB = (Z ◁ (k • G)) ≫ cZ) : (d.adjoint G ▷ B) ≫ cB = (Z ◁ G) ≫ cZ := by
  rw [map_smulₛₗ, hr, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
    Linear.smul_comp] at h
  exact smul_right_injective _ hk h

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- **A chart which is its own mirror for the caps stays so after a unitary of its target**, for the cap of the target
transported by the unitary. -/
theorem mirror_comp_unitary' {B Z Z' : C} (G : B ⟶ Z) (p : Z ⟶ Z') (pa : Z' ⟶ Z) (hp : p ≫ pa = 𝟙 Z)
    (hpa : d.adjoint (G ≫ p) = pa ≫ d.adjoint G) (cB : B ⊗ B ⟶ 𝟙_ C) (cZ : Z ⊗ Z ⟶ 𝟙_ C)
    (h : (d.adjoint G ▷ B) ≫ cB = (Z ◁ G) ≫ cZ) :
    (d.adjoint (G ≫ p) ▷ B) ≫ cB = (Z' ◁ (G ≫ p)) ≫ (pa ⊗ₘ pa) ≫ cZ := by
  have e : (Z' ◁ p) ≫ (pa ⊗ₘ pa) = pa ▷ Z := by
    rw [MonoidalCategory.tensorHom_def', ← MonoidalCategory.whiskerLeft_comp_assoc, hp,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  rw [hpa, MonoidalCategory.comp_whiskerRight, Category.assoc, h, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    reassoc_of% e, ← whisker_exchange_assoc]

/-- `mirror_comp_unitary'` with the adjoint of the unitary. -/
theorem mirror_comp_unitary {B Z Z' : C} (G : B ⟶ Z) (p : Z ⟶ Z') (hp : p ≫ d.adjoint p = 𝟙 Z)
    (cB : B ⊗ B ⟶ 𝟙_ C) (cZ : Z ⊗ Z ⟶ 𝟙_ C) (h : (d.adjoint G ▷ B) ≫ cB = (Z ◁ G) ≫ cZ) :
    (d.adjoint (G ≫ p) ▷ B) ≫ cB = (Z' ◁ (G ≫ p)) ≫ (d.adjoint p ⊗ₘ d.adjoint p) ≫ cZ :=
  mirror_comp_unitary' d G p (d.adjoint p) hp (d.adjoint_comp G p) cB cZ h

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The tensor product of two inverse right unitors is unitary. -/
theorem rightUnitorInv_tensor_unitary (Z₁ Z₂ : C) :
    ((ρ_ Z₁).inv ⊗ₘ (ρ_ Z₂).inv) ≫ d.adjoint ((ρ_ Z₁).inv ⊗ₘ (ρ_ Z₂).inv) = 𝟙 _ := by
  have hρ : ∀ Z : C, d.adjoint (ρ_ Z).inv = (ρ_ Z).hom := fun Z => by
    rw [← d.adjoint_rightUnitor, d.adjoint_adjoint]
  rw [MonoidalCategory.tensorHom_def, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, hρ, hρ]
  monoidal

/-- **The chart of the first block, unscaled and after a unitary, is its own mirror** when the chart with the scaled
unit of the second block is, for a nonzero real scale. -/
theorem blockChart_mirror_unscaled_true {A B H Z Z' : C} {u u₀ : 𝟙_ C ⟶ B} {k : ℂ} (hk : k ≠ 0)
    (hr : (starRingEnd ℂ) k = k) (hu : u = k • u₀) (χ₁ : A ⊗ B ⟶ H) (χ₂ : H ⟶ Z) (p : Z ⟶ Z')
    (hp : p ≫ d.adjoint p = 𝟙 Z) (FA : A ⊗ A ⟶ 𝟙_ C) (cZ : Z ⊗ Z ⟶ 𝟙_ C)
    (m : (d.adjoint ((ρ_ A).inv ≫ (A ◁ u) ≫ χ₁ ≫ χ₂) ▷ A) ≫ FA = (Z ◁ ((ρ_ A).inv ≫ (A ◁ u) ≫ χ₁ ≫ χ₂)) ≫ cZ) :
    (d.adjoint ((ρ_ A).inv ≫ (A ◁ u₀) ≫ χ₁ ≫ χ₂ ≫ p) ▷ A) ≫ FA =
      (Z' ◁ ((ρ_ A).inv ≫ (A ◁ u₀) ≫ χ₁ ≫ χ₂ ≫ p)) ≫ (d.adjoint p ⊗ₘ d.adjoint p) ≫ cZ := by
  subst hu
  have e : (ρ_ A).inv ≫ (A ◁ (k • u₀)) ≫ χ₁ ≫ χ₂ = k • ((ρ_ A).inv ≫ (A ◁ u₀) ≫ χ₁ ≫ χ₂) := by
    rw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]
  rw [e] at m
  have m' := mirror_of_smul d _ FA cZ hk hr m
  have m'' := mirror_comp_unitary d _ p hp FA cZ m'
  simpa only [Category.assoc] using m''

/-- **The chart of the second block, unscaled and after a unitary, is its own mirror** when the chart with the scaled
unit of the first block is, for a nonzero real scale. -/
theorem blockChart_mirror_unscaled_false {A B H Z Z' : C} {u u₀ : 𝟙_ C ⟶ A} {k : ℂ} (hk : k ≠ 0)
    (hr : (starRingEnd ℂ) k = k) (hu : u = k • u₀) (χ₁ : A ⊗ B ⟶ H) (χ₂ : H ⟶ Z) (p : Z ⟶ Z')
    (hp : p ≫ d.adjoint p = 𝟙 Z) (FB : B ⊗ B ⟶ 𝟙_ C) (cZ : Z ⊗ Z ⟶ 𝟙_ C)
    (m : (d.adjoint ((λ_ B).inv ≫ (u ▷ B) ≫ χ₁ ≫ χ₂) ▷ B) ≫ FB = (Z ◁ ((λ_ B).inv ≫ (u ▷ B) ≫ χ₁ ≫ χ₂)) ≫ cZ) :
    (d.adjoint ((λ_ B).inv ≫ (u₀ ▷ B) ≫ χ₁ ≫ χ₂ ≫ p) ▷ B) ≫ FB =
      (Z' ◁ ((λ_ B).inv ≫ (u₀ ▷ B) ≫ χ₁ ≫ χ₂ ≫ p)) ≫ (d.adjoint p ⊗ₘ d.adjoint p) ≫ cZ := by
  subst hu
  have e : (λ_ B).inv ≫ ((k • u₀) ▷ B) ≫ χ₁ ≫ χ₂ = k • ((λ_ B).inv ≫ (u₀ ▷ B) ≫ χ₁ ≫ χ₂) := by
    rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]
  rw [e] at m
  have m' := mirror_of_smul d _ FB cZ hk hr m
  have m'' := mirror_comp_unitary d _ p hp FB cZ m'
  simpa only [Category.assoc] using m''

/-- **The Frobenius form of scaled products and units is the unscaled form** when the scales are inverse and the unit
scale is real. -/
theorem form_of_scaled {A : C} {m m₀ : A ⊗ A ⟶ A} {u u₀ : 𝟙_ C ⟶ A} {k k' : ℂ} (hm : m = k • m₀) (hu : u = k' • u₀)
    (hkk : k * k' = 1) (hr : (starRingEnd ℂ) k' = k') : m ≫ d.adjoint u = m₀ ≫ d.adjoint u₀ := by
  subst hm hu
  have hkk' : k' * k = 1 := by rw [mul_comm]; exact hkk
  simp only [map_smulₛₗ, hr, Linear.smul_comp, Linear.comp_smul, smul_smul, hkk', one_smul]

end SymPlGH.Evaluation.Odd.Structure
