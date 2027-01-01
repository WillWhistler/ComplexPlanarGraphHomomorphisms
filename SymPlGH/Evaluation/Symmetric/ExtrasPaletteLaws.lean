module

public import SymPlGH.Evaluation.Symmetric.ExtrasCentralFunctor

/-!
# The central image of the plus part commutes with the daggers

See Lemma 17.16, with Section 17 (the dagger of the opening needs the central image to commute with the
daggers). The central image of the central functor of
the plus part into the palette with the extras is the inclusion of the plus part, so it carries
adjoints to adjoints (`extras_paletteAdjoint`), and its comparisons are the identities of the
projections, so their adjoints are their inverses (`extras_paletteUnit`, `extras_paletteTensor`).
These are the inputs `paletteAdjoint`, `paletteUnit`, `paletteTensor` of the opening.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric.CodeOpeningData

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Tensor.Opening

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}
  {K : CodeOpeningData Φ Kin}

attribute [local instance] openedMonoidal monoidal_opened_preadditive monoidal_opened_linear openedBraided
  Extension.openedMonoidal₂ Extension.mapOMonoidal
attribute [local instance] extended_congruence nullRel_whiskerStable component₂Preadditive
  component₂Linear component₂Monoidal component₂MonoidalPreadditive component₂MonoidalLinear
  to_component₂additive to_component₂linear toComponent₂Monoidal
attribute [local instance] component_congruence component_whisker_stable componentPreadditive componentLinear
  componentMonoidal componentBraided component_monoidal_preadditive component_monoidal_linear
attribute [local instance] IdempotentCompletion.monoidal IdempotentCompletion.braided karoubiLinear
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear
attribute [local instance] paletteProjectionMonoidal palette₂ProjectionMonoidal paletteInclusionMonoidal
attribute [local instance] OpenedGrades.group OpenedGrades.fintype OpenedGrades.decEq
attribute [local instance] to_ext_component_additive toExtComponentMonoidal
  IdempotentCompletion.liftFunctorMonoidal

variable {χ : K.ComponentDatum} (G : K.OpenedGrades χ)
  [LeftRigidCategory (UnitPalette χ)] [IsIdempotentComplete (UnitPalette χ)]
  (T : G.paletteGrades.toStructuralGrading.Balanced) (hZ : ZeroGradePasses χ G)

attribute [local instance] extrasJBraided

attribute [local irreducible] paletteInclusion in
/-- **The central image carries adjoints to adjoints.** -/
theorem extras_paletteAdjoint {A B : G.paletteGrades.Even T} (f : A ⟶ B) :
    (paletteDagger₂ χ).adjoint ((centralImage (extrasJ G T hZ)).map f) =
      (centralImage (extrasJ G T hZ)).map
        (((paletteDagger (χ := χ)).fullSubcategory (G.paletteGrades.evenProperty T)).adjoint f) :=
  (paletteInclusion_map_adjoint χ f.hom).symm

set_option maxHeartbeats 300000 in
/-- The underlying arrow of the unit comparison of the central image of the plus part is the
    identity. -/
theorem centralImage_ε_f :
    (Functor.LaxMonoidal.ε (centralImage (extrasJ G T hZ))).hom.f = 𝟙 _ := by
  change (𝟙 _ ≫ (Functor.LaxMonoidal.ε (evenIncl G T))).hom.f = _
  rw [Category.id_comp]
  exact evenIncl_ε_f G T

set_option maxHeartbeats 900000 in
/-- The underlying arrow of the tensor comparison of the central image of the plus part is the
    tensor of the two projections. -/
theorem centralImage_μ_f (A B : G.paletteGrades.Even T) :
    (Functor.LaxMonoidal.μ (centralImage (extrasJ G T hZ)) A B).hom.f =
      (toExtComponent χ).map A.obj.obj.p ⊗ₘ (toExtComponent χ).map B.obj.obj.p := by
  change (𝟙 _ ≫ (Functor.LaxMonoidal.μ (evenIncl G T) A B)).hom.f = _
  rw [Category.id_comp]
  exact evenIncl_μ_f G T A B

/-- **The unit comparison of the central image is unitary.** -/
theorem extras_paletteUnit :
    (paletteDagger₂ χ).adjoint (Functor.LaxMonoidal.ε (centralImage (extrasJ G T hZ))) =
      Functor.OplaxMonoidal.η (centralImage (extrasJ G T hZ)) := by
  apply DaggerKaroubi.underlying_injective
  have h2 := congrArg (fun g => g.hom.f) (Functor.Monoidal.ε_η (centralImage (extrasJ G T hZ)))
  simp only [ObjectProperty.FullSubcategory.comp_hom, Karoubi.comp_f] at h2
  rw [centralImage_ε_f] at h2
  change (component₂Dagger χ).adjoint (Functor.LaxMonoidal.ε (centralImage (extrasJ G T hZ))).hom.f = _
  rw [centralImage_ε_f]
  exact ((component₂Dagger χ).adjoint_id _).trans (h2.symm.trans (Category.id_comp _))

set_option maxHeartbeats 400000 in
/-- **The tensor comparison of the central image is unitary.** -/
theorem extras_paletteTensor (A B : G.paletteGrades.Even T) :
    (paletteDagger₂ χ).adjoint (Functor.OplaxMonoidal.δ (centralImage (extrasJ G T hZ)) A B) =
      Functor.LaxMonoidal.μ (centralImage (extrasJ G T hZ)) A B := by
  apply DaggerKaroubi.underlying_injective
  have pA : (component₂Dagger χ).adjoint ((toExtComponent χ).map A.obj.obj.p) =
      (toExtComponent χ).map A.obj.obj.p := by rw [← toExtComponent_adjoint]; exact congrArg _ A.obj.property
  have pB : (component₂Dagger χ).adjoint ((toExtComponent χ).map B.obj.obj.p) =
      (toExtComponent χ).map B.obj.obj.p := by rw [← toExtComponent_adjoint]; exact congrArg _ B.obj.property
  have h2 := congrArg (fun g => g.hom.f) (Functor.Monoidal.μ_δ (centralImage (extrasJ G T hZ)) A B)
  simp only [ObjectProperty.FullSubcategory.comp_hom, Karoubi.comp_f] at h2
  have hδ : (Functor.OplaxMonoidal.δ (centralImage (extrasJ G T hZ)) A B).hom.f =
      (toExtComponent χ).map A.obj.obj.p ⊗ₘ (toExtComponent χ).map B.obj.obj.p := by
    rw [← Karoubi.p_comp (Functor.OplaxMonoidal.δ (centralImage (extrasJ G T hZ)) A B).hom]
    have hs : ((centralImage (extrasJ G T hZ)).obj (A ⊗ B)).obj.p =
        (Functor.LaxMonoidal.μ (centralImage (extrasJ G T hZ)) A B).hom.f := by
      rw [centralImage_μ_f]
      exact toExtComponent_tensorHom χ A.obj.obj.p B.obj.obj.p
    rw [hs]
    exact h2.trans rfl
  change (component₂Dagger χ).adjoint (Functor.OplaxMonoidal.δ (centralImage (extrasJ G T hZ)) A B).hom.f = _
  have ht : (component₂Dagger χ).adjoint
      ((toExtComponent χ).map A.obj.obj.p ⊗ₘ (toExtComponent χ).map B.obj.obj.p) =
      (toExtComponent χ).map A.obj.obj.p ⊗ₘ (toExtComponent χ).map B.obj.obj.p := by
    rw [DaggerKaroubi.adjoint_tensor (component₂Dagger χ), pA, pB]
  rw [hδ]
  exact ht.trans (centralImage_μ_f G T hZ A B).symm

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
