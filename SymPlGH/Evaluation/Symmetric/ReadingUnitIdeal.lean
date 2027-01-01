module

public import SymPlGH.Evaluation.Symmetric.ReadingComp

/-!
# Readings whose nonzero maps generate the unit

See Lemma 17.16. An arrow `u`
generates the unit as a two-sided tensor ideal (`UnitInIdeal u`) when `𝟙 (𝟙_ Q)` factors as
`a ≫ (Z₁ ◁ (u ▷ Z₂)) ≫ b`. A monoidal functor carries such a factorization to one of the image
(`UnitInIdeal.map`), and in a category with a nonzero unit no such arrow vanishes
(`UnitInIdeal.ne_zero`). So a reading all of whose nonzero read maps generate the unit
(`GeneratedReading.UnitDetects`) stays faithful along every monoidal additive functor into a category
with a nonzero unit (`GeneratedReading.faithful_of_unitDetects`), and the composite reading again has
the property (`GeneratedReading.unitDetects_comp`). A monoidal additive functor into a category with a
nonzero unit has a source with a nonzero unit (`unit_ne_zero_of_map`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening

universe u v u' v'

section Ideal

variable {Q : Type u} [Category.{v} Q] [MonoidalCategory Q]
variable {Q' : Type u'} [Category.{v'} Q'] [MonoidalCategory Q']

/-- **The arrow `u` generates the unit as a two-sided tensor ideal.** -/
def UnitInIdeal {X Y : Q} (u : X ⟶ Y) : Prop :=
  ∃ (Z₁ Z₂ : Q) (a : 𝟙_ Q ⟶ Z₁ ⊗ (X ⊗ Z₂)) (b : Z₁ ⊗ (Y ⊗ Z₂) ⟶ 𝟙_ Q),
    a ≫ (Z₁ ◁ (u ▷ Z₂)) ≫ b = 𝟙 (𝟙_ Q)

open Functor.LaxMonoidal Functor.OplaxMonoidal in
/-- **A monoidal functor carries a generator of the unit to a generator of the unit.** -/
theorem UnitInIdeal.map (Φ : Q ⥤ Q') [Φ.Monoidal] {X Y : Q} {u : X ⟶ Y} (h : UnitInIdeal u) :
    UnitInIdeal (Φ.map u) := by
  obtain ⟨Z₁, Z₂, a, b, hab⟩ := h
  refine ⟨Φ.obj Z₁, Φ.obj Z₂, ε Φ ≫ Φ.map a ≫ δ Φ _ _ ≫ (Φ.obj Z₁ ◁ δ Φ _ _),
    (Φ.obj Z₁ ◁ μ Φ _ _) ≫ μ Φ _ _ ≫ Φ.map b ≫ η Φ, ?_⟩
  have e : Φ.map (Z₁ ◁ (u ▷ Z₂)) =
      δ Φ _ _ ≫ (Φ.obj Z₁ ◁ δ Φ _ _) ≫ (Φ.obj Z₁ ◁ (Φ.map u ▷ Φ.obj Z₂)) ≫
        (Φ.obj Z₁ ◁ μ Φ _ _) ≫ μ Φ _ _ := by
    rw [Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerRight]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have h2 := congrArg Φ.map hab
  rw [Φ.map_comp, Φ.map_comp, e, Φ.map_id] at h2
  calc (ε Φ ≫ Φ.map a ≫ δ Φ _ _ ≫ (Φ.obj Z₁ ◁ δ Φ _ _)) ≫ (Φ.obj Z₁ ◁ (Φ.map u ▷ Φ.obj Z₂)) ≫
        (Φ.obj Z₁ ◁ μ Φ _ _) ≫ μ Φ _ _ ≫ Φ.map b ≫ η Φ
      = ε Φ ≫ (Φ.map a ≫ (δ Φ _ _ ≫ (Φ.obj Z₁ ◁ δ Φ _ _) ≫ (Φ.obj Z₁ ◁ (Φ.map u ▷ Φ.obj Z₂)) ≫
        (Φ.obj Z₁ ◁ μ Φ _ _) ≫ μ Φ _ _) ≫ Φ.map b) ≫ η Φ := by
        simp only [Category.assoc]
    _ = 𝟙 _ := by rw [h2, Category.id_comp, Functor.Monoidal.ε_η]

variable [Preadditive Q] [MonoidalPreadditive Q]

/-- **A generator of the unit is nonzero** when the unit has a nonzero identity. -/
theorem UnitInIdeal.ne_zero (live : 𝟙 (𝟙_ Q) ≠ 0) {X Y : Q} {u : X ⟶ Y} (h : UnitInIdeal u) : u ≠ 0 := by
  rintro rfl
  obtain ⟨Z₁, Z₂, a, b, hab⟩ := h
  simp only [MonoidalPreadditive.zero_whiskerRight, MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp,
    Limits.comp_zero] at hab
  exact live hab.symm

open Functor.LaxMonoidal Functor.OplaxMonoidal in
/-- **The source of a monoidal additive functor into a category with a nonzero unit has a nonzero
unit.** -/
theorem unit_ne_zero_of_map [Preadditive Q'] (Φ : Q ⥤ Q') [Φ.Monoidal] [Φ.Additive]
    (live : 𝟙 (𝟙_ Q') ≠ 0) : 𝟙 (𝟙_ Q) ≠ 0 := by
  intro h
  apply live
  rw [← Functor.Monoidal.ε_η Φ, ← Category.id_comp (η Φ), ← Φ.map_id, h, Φ.map_zero, Limits.zero_comp,
    Limits.comp_zero]

end Ideal

section DaggerTensor

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
variable {Q' : Type u'} [Category.{v'} Q'] [Preadditive Q'] [Linear ℂ Q'] [MonoidalCategory Q']

/-- **A dagger tensor functor**: a monoidal functor preserving the adjoints whose comparison maps are
unitary. -/
structure DaggerTensorFunctor (d : MonoidalDagger Q) (d' : MonoidalDagger Q') (Φ : Q ⥤ Q') [Φ.Monoidal] :
    Prop where
  map_adjoint : ∀ {X Y : Q} (f : X ⟶ Y), Φ.map (d.adjoint f) = d'.adjoint (Φ.map f)
  μ_unitary : ∀ X Y : Q, d'.adjoint (Functor.Monoidal.μIso Φ X Y).hom = (Functor.Monoidal.μIso Φ X Y).inv
  ε_unitary : d'.adjoint (Functor.Monoidal.εIso Φ).hom = (Functor.Monoidal.εIso Φ).inv

open Functor.LaxMonoidal Functor.OplaxMonoidal in
/-- **Dagger tensor functors compose.** -/
theorem DaggerTensorFunctor.comp {Q'' : Type*} [Category Q''] [Preadditive Q''] [Linear ℂ Q'']
    [MonoidalCategory Q''] {d : MonoidalDagger Q} {d' : MonoidalDagger Q'} {d'' : MonoidalDagger Q''}
    {Φ : Q ⥤ Q'} {Ψ : Q' ⥤ Q''} [hΦ : Φ.Monoidal] [hΨ : Ψ.Monoidal] (h₁ : DaggerTensorFunctor d d' Φ)
    (h₂ : DaggerTensorFunctor d' d'' Ψ) : DaggerTensorFunctor d d'' (Φ ⋙ Ψ) where
  map_adjoint f := by
    rw [Functor.comp_map, Functor.comp_map, h₁.map_adjoint, h₂.map_adjoint]
  μ_unitary X Y := by
    have a := h₁.μ_unitary X Y
    have b := h₂.μ_unitary (Φ.obj X) (Φ.obj Y)
    rw [Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv] at a b ⊢
    rw [Functor.LaxMonoidal.comp_μ, Functor.OplaxMonoidal.comp_δ, d''.adjoint_comp, ← h₂.map_adjoint, a, b]
  ε_unitary := by
    have a := h₁.ε_unitary
    have b := h₂.ε_unitary
    rw [Functor.Monoidal.εIso_hom, Functor.Monoidal.εIso_inv] at a b ⊢
    rw [Functor.LaxMonoidal.comp_ε, Functor.OplaxMonoidal.comp_η, d''.adjoint_comp, ← h₂.map_adjoint, a, b]

/-- **A monoidal additive functor into a category with a nonzero unit kills no generator of the
unit.** -/
theorem UnitInIdeal.map_ne_zero [MonoidalPreadditive Q'] (Φ : Q ⥤ Q') [Φ.Monoidal]
    (live : 𝟙 (𝟙_ Q') ≠ 0) {X Y : Q} {u : X ⟶ Y} (h : UnitInIdeal u) : Φ.map u ≠ 0 :=
  (h.map Φ).ne_zero live

/-- A dagger tensor functor for one monoidal dagger on the target is one for any monoidal dagger with the
same adjoint. -/
theorem DaggerTensorFunctor.ofEq {d : MonoidalDagger Q} {d' d'' : MonoidalDagger Q'} {Φ : Q ⥤ Q'} [Φ.Monoidal]
    (h : DaggerTensorFunctor d d' Φ) (e : d'.toComplexDagger = d''.toComplexDagger) :
    DaggerTensorFunctor d d'' Φ := by
  obtain ⟨c, _, _, _, _, _⟩ := d'
  obtain ⟨c', _, _, _, _, _⟩ := d''
  cases e
  exact h

/-- The composite of two monoidal functors with the given monoidal structures. -/
abbrev monoidalCompOf {Q'' : Type*} [Category Q''] [MonoidalCategory Q''] (Φ : Q ⥤ Q') (Ψ : Q' ⥤ Q'')
    (hΦ : Φ.Monoidal) (hΨ : Ψ.Monoidal) : (Φ ⋙ Ψ).Monoidal := inferInstance

end DaggerTensor

namespace GeneratedReading

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q]
variable {Q' : Type u'} [Category.{v'} Q'] [Preadditive Q'] [Linear ℂ Q'] [MonoidalCategory Q']
  [MonoidalPreadditive Q'] [MonoidalLinear ℂ Q']
variable {d : MonoidalDagger Q} {d' : MonoidalDagger Q'} {L : Type} {F : Alphabet L}

/-- **Every nonzero read map generates the unit.** -/
def UnitDetects (R : GeneratedReading d F) : Prop :=
  ∀ {X Y : Word L} (f : F.homSpan X Y), R.G f ≠ 0 → UnitInIdeal (R.G f)

/-- **A reading whose nonzero maps generate the unit is not killed** by a monoidal functor into a
category with a nonzero unit. -/
theorem faithful_of_unitDetects {R : GeneratedReading d F} (hR : R.UnitDetects) (Φ : Q ⥤ Q') [Φ.Monoidal]
    (live : 𝟙 (𝟙_ Q') ≠ 0) {X Y : Word L} (f : F.homSpan X Y) (h : Φ.map (R.G f) = 0) : R.G f = 0 := by
  by_contra hf
  exact ((hR f hf).map Φ).ne_zero live h

/-- The image of a read map whose image is nonzero generates the unit. -/
theorem unitInIdeal_map {R : GeneratedReading d F} (hR : R.UnitDetects) (Φ : Q ⥤ Q') [Φ.Monoidal]
    [Φ.Additive] {X Y : Word L} (f : F.homSpan X Y) (hf : Φ.map (R.G f) ≠ 0) : UnitInIdeal (Φ.map (R.G f)) := by
  have hf' : R.G f ≠ 0 := fun h0 => hf (by rw [h0, Φ.map_zero])
  exact (hR f hf').map Φ

end GeneratedReading

end SymPlGH.Evaluation.Symmetric
