module

public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.Meta.UnusedNames
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Tactic.Alias
public import Batteries.Tactic.SeqFocus
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.GRewrite

/-!
# Cables of passages carried along an isometric inclusion

In a monoidal category, let `ι : U ⟶ H` be a map with a left inverse `j` (`ι ≫ j = 𝟙`), `e` an idempotent of `U`
and `Π = j ≫ e ≫ ι` the projection carried to `H`. A passage `π` of `U` through an object `L`, natural for `e`, is
carried to the passage `(j ▷ L) ≫ π ≫ (L ◁ ι)` of `H`; cut by `Π` at its output and at its input it is the passage
`(e ▷ L) ≫ π` of `U` carried along `ι` (`isoCable_letter`). The passage through the unit cut by `Π` is the passage
`ρ ≫ e ≫ λ⁻¹` of `U` carried along `ι` (`isoCable_unit`), and the cable through a tensor product of two passages
carried along `ι` is the carried cable (`isoCable_tensor`), when the first passage of `U` is fixed by `e` at its output
(`isoCable_cut_unit`, `isoCable_cut_letter`, `isoCable_cut_tensor`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory

variable {C : Type*} [Category C] [MonoidalCategory C] {H U : C} {ι : U ⟶ H} {j : H ⟶ U} {e : U ⟶ U}

/-- **The passage through the unit cut by the carried projection is the cut passage carried along the inclusion.** -/
theorem isoCable_unit :
    ((j ≫ e ≫ ι) ▷ 𝟙_ C) ≫ ((ρ_ H).hom ≫ (λ_ H).inv) = (j ▷ 𝟙_ C) ≫ ((ρ_ U).hom ≫ e ≫ (λ_ U).inv) ≫ (𝟙_ C ◁ ι) := by
  simp only [Category.assoc, rightUnitor_naturality_assoc, ← leftUnitor_inv_naturality]

/-- **A passage cut by the carried projection is the cut passage carried along the inclusion**, for a passage
natural for the idempotent. -/
theorem isoCable_letter (hιj : ι ≫ j = 𝟙 U) (he : e ≫ e = e) {L : C} (π : U ⊗ L ⟶ L ⊗ U)
    (hπ : (e ▷ L) ≫ π = π ≫ (L ◁ e)) :
    ((j ≫ e ≫ ι) ▷ L) ≫ (((j ▷ L) ≫ π ≫ (L ◁ ι)) ≫ (L ◁ (j ≫ e ≫ ι))) = (j ▷ L) ≫ ((e ▷ L) ≫ π) ≫ (L ◁ ι) := by
  have h1 : ι ≫ j ≫ e ≫ ι = e ≫ ι := by rw [reassoc_of% hιj]
  have h2 : (j ≫ e ≫ ι) ≫ j = j ≫ e := by simp only [Category.assoc, hιj, Category.comp_id]
  calc ((j ≫ e ≫ ι) ▷ L) ≫ (((j ▷ L) ≫ π ≫ (L ◁ ι)) ≫ (L ◁ (j ≫ e ≫ ι)))
      = (((j ≫ e ≫ ι) ≫ j) ▷ L) ≫ π ≫ (L ◁ (ι ≫ j ≫ e ≫ ι)) := by
        simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    _ = (j ▷ L) ≫ ((e ▷ L) ≫ π ≫ (L ◁ e)) ≫ (L ◁ ι) := by
        rw [h1, h2]
        simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    _ = (j ▷ L) ≫ ((e ▷ L) ≫ π) ≫ (L ◁ ι) := by
        rw [← hπ, ← Category.assoc (e ▷ L), ← comp_whiskerRight, he]

/-- The cut passage through the unit is fixed by the idempotent at its output. -/
theorem isoCable_cut_unit (he : e ≫ e = e) :
    ((ρ_ U).hom ≫ e ≫ (λ_ U).inv) ≫ (𝟙_ C ◁ e) = (ρ_ U).hom ≫ e ≫ (λ_ U).inv := by
  rw [Category.assoc, Category.assoc, ← leftUnitor_inv_naturality, ← Category.assoc e, he]

/-- The cut passage through a letter is fixed by the idempotent at its output. -/
theorem isoCable_cut_letter (he : e ≫ e = e) {L : C} (π : U ⊗ L ⟶ L ⊗ U) (hπ : (e ▷ L) ≫ π = π ≫ (L ◁ e)) :
    ((e ▷ L) ≫ π) ≫ (L ◁ e) = (e ▷ L) ≫ π := by
  rw [Category.assoc, ← hπ, ← Category.assoc, ← comp_whiskerRight, he]

/-- The cable of two passages is fixed by the idempotent at its output when the second passage is. -/
theorem isoCable_cut_tensor {T₁ T₂ : C} (K₁ : U ⊗ T₁ ⟶ T₁ ⊗ U) {K₂ : U ⊗ T₂ ⟶ T₂ ⊗ U}
    (hK₂ : K₂ ≫ (T₂ ◁ e) = K₂) :
    ((α_ U T₁ T₂).inv ≫ (K₁ ▷ T₂) ≫ (α_ T₁ U T₂).hom ≫ (T₁ ◁ K₂) ≫ (α_ T₁ T₂ U).inv) ≫ ((T₁ ⊗ T₂) ◁ e) =
      (α_ U T₁ T₂).inv ≫ (K₁ ▷ T₂) ≫ (α_ T₁ U T₂).hom ≫ (T₁ ◁ K₂) ≫ (α_ T₁ T₂ U).inv := by
  calc ((α_ U T₁ T₂).inv ≫ (K₁ ▷ T₂) ≫ (α_ T₁ U T₂).hom ≫ (T₁ ◁ K₂) ≫ (α_ T₁ T₂ U).inv) ≫ ((T₁ ⊗ T₂) ◁ e)
      = (α_ U T₁ T₂).inv ≫ (K₁ ▷ T₂) ≫ (α_ T₁ U T₂).hom ≫ (T₁ ◁ (K₂ ≫ (T₂ ◁ e))) ≫ (α_ T₁ T₂ U).inv := by
        monoidal
    _ = _ := by rw [hK₂]

/-- **The cable of two passages carried along the inclusion and cut by the carried projection is the carried cable**,
when the first passage of `U` is fixed by the idempotent at its output. -/
theorem isoCable_tensor (hιj : ι ≫ j = 𝟙 U) {T₁ T₂ : C} {c₁ : H ⊗ T₁ ⟶ T₁ ⊗ H} {c₂ : H ⊗ T₂ ⟶ T₂ ⊗ H}
    {K₁ : U ⊗ T₁ ⟶ T₁ ⊗ U} {K₂ : U ⊗ T₂ ⟶ T₂ ⊗ U}
    (h₁ : ((j ≫ e ≫ ι) ▷ T₁) ≫ c₁ = (j ▷ T₁) ≫ K₁ ≫ (T₁ ◁ ι)) (hK₁ : K₁ ≫ (T₁ ◁ e) = K₁)
    (h₂ : ((j ≫ e ≫ ι) ▷ T₂) ≫ c₂ = (j ▷ T₂) ≫ K₂ ≫ (T₂ ◁ ι)) :
    ((j ≫ e ≫ ι) ▷ (T₁ ⊗ T₂)) ≫ ((α_ H T₁ T₂).inv ≫ (c₁ ▷ T₂) ≫ (α_ T₁ H T₂).hom ≫ (T₁ ◁ c₂) ≫ (α_ T₁ T₂ H).inv) =
      (j ▷ (T₁ ⊗ T₂)) ≫ ((α_ U T₁ T₂).inv ≫ (K₁ ▷ T₂) ≫ (α_ T₁ U T₂).hom ≫ (T₁ ◁ K₂) ≫ (α_ T₁ T₂ U).inv) ≫
        ((T₁ ⊗ T₂) ◁ ι) := by
  have hι : (T₁ ◁ e) ≫ (T₁ ◁ ι) = (T₁ ◁ ι) ≫ (T₁ ◁ (j ≫ e ≫ ι)) := by
    rw [← whiskerLeft_comp, ← whiskerLeft_comp, reassoc_of% hιj]
  calc ((j ≫ e ≫ ι) ▷ (T₁ ⊗ T₂)) ≫ ((α_ H T₁ T₂).inv ≫ (c₁ ▷ T₂) ≫ (α_ T₁ H T₂).hom ≫ (T₁ ◁ c₂) ≫
        (α_ T₁ T₂ H).inv)
      = (α_ H T₁ T₂).inv ≫ ((((j ≫ e ≫ ι) ▷ T₁) ≫ c₁) ▷ T₂) ≫ (α_ T₁ H T₂).hom ≫ (T₁ ◁ c₂) ≫
          (α_ T₁ T₂ H).inv := by
        monoidal
    _ = (α_ H T₁ T₂).inv ≫ (((j ▷ T₁) ≫ K₁ ≫ ((T₁ ◁ e) ≫ (T₁ ◁ ι))) ▷ T₂) ≫ (α_ T₁ H T₂).hom ≫ (T₁ ◁ c₂) ≫
          (α_ T₁ T₂ H).inv := by
        rw [h₁, ← Category.assoc K₁, hK₁]
    _ = (α_ H T₁ T₂).inv ≫ (((j ▷ T₁) ≫ K₁ ≫ (T₁ ◁ ι)) ▷ T₂) ≫ (α_ T₁ H T₂).hom ≫
          (T₁ ◁ (((j ≫ e ≫ ι) ▷ T₂) ≫ c₂)) ≫ (α_ T₁ T₂ H).inv := by
        rw [hι]
        monoidal
    _ = (α_ H T₁ T₂).inv ≫ (((j ▷ T₁) ≫ K₁) ▷ T₂) ≫ (α_ T₁ U T₂).hom ≫
          (T₁ ◁ (((ι ≫ j) ▷ T₂) ≫ K₂ ≫ (T₂ ◁ ι))) ≫ (α_ T₁ T₂ H).inv := by
        rw [h₂]
        monoidal
    _ = _ := by
        rw [hιj, id_whiskerRight, Category.id_comp]
        monoidal

end SymPlGH.Evaluation.Odd.Detectors
