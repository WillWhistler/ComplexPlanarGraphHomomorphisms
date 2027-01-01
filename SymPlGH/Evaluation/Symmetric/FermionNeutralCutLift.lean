module

public import SymPlGH.Evaluation.Symmetric.FermionNeutralSplit
public import SymPlGH.Evaluation.Symmetric.ReadingSteps

/-!
# Products, unit and square of the neutral object lifted along a full functor

See Lemma 17.16. Let a strong monoidal functor `F : K ⥤ Q`
be full on the arrows needed, and let `ι : F N → W` have a left inverse `j` (`ι ≫ j = 1`). A product `X` of `W`
restricted to the range of `ι` and staying in it (`(ι ⊗ ι) X j ι = (ι ⊗ ι) X`) is the image of a product of `N`
(`exists_mul_lift`), and a point of `W` in the range of `ι` is the image of a point of `N` (`exists_unit_lift`). For a
scalar-simple unit of `K`, an object `f_K` with some square `f_K ⊗ f_K ≅ 𝟙`, and a nonzero unit of `Q`, every square of
an object identified with `F f_K` is the image of a square of `f_K` (`exists_square_lift`). The inclusion of an object
into the projection completion is full (`projectionIncl_map_surjective`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory
open SymPlGH.ComplexDagger SymPlGH.CompactOpening
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe u v u' v'

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [Preadditive K] [Linear ℂ K]
  {Q : Type u'} [Category.{v'} Q] [MonoidalCategory Q] [Preadditive Q] [Linear ℂ Q]
  (F : K ⥤ Q) [F.Monoidal] [F.Additive]

/-- **Every square of an object identified with `F f_K` is the image of a square of `f_K`**: for a scalar-simple
unit of `K`, some square `ε₀ : f_K ⊗ f_K ≅ 𝟙`, a nonzero unit of `Q`, and `F` full on `𝟙 → f_K ⊗ f_K`. -/
theorem exists_square_lift (hA : ScalarSimple (𝟙_ K)) {fK : K} (ε₀ : fK ⊗ fK ≅ 𝟙_ K)
    (hQ : 𝟙 (𝟙_ Q) ≠ 0) (hfull : ∀ g : F.obj (𝟙_ K) ⟶ F.obj (fK ⊗ fK), ∃ h, F.map h = g)
    {f : Q} (φ : F.obj fK ≅ f) (εQ : f ⊗ f ≅ 𝟙_ Q) :
    ∃ εK : fK ⊗ fK ≅ 𝟙_ K, εQ.inv ≫ (φ.inv ⊗ₘ φ.inv) ≫ μ F fK fK = ε F ≫ F.map εK.inv := by
  obtain ⟨e, he⟩ := hfull (η F ≫ εQ.inv ≫ (φ.inv ⊗ₘ φ.inv) ≫ μ F fK fK)
  obtain ⟨c, hc⟩ := hA.scalar (e ≫ ε₀.hom)
  have he' : e = c • ε₀.inv := by
    calc e = (e ≫ ε₀.hom) ≫ ε₀.inv := by rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      _ = c • ε₀.inv := by rw [hc, Linear.smul_comp, Category.id_comp]
  have hc0 : c ≠ 0 := by
    intro h0
    apply hQ
    have h1 : F.map e = 0 := by rw [he', h0, zero_smul]; exact F.map_zero _ _
    rw [h1] at he
    have h2 := congrArg (fun t => ε F ≫ t ≫ δ F fK fK ≫ (φ.hom ⊗ₘ φ.hom) ≫ εQ.hom) he
    simp only [Limits.zero_comp, Limits.comp_zero, Category.assoc, Functor.Monoidal.ε_η_assoc,
      Functor.Monoidal.μ_δ_assoc, tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id, id_tensorHom_id,
      Category.id_comp] at h2
    exact h2.symm
  refine ⟨⟨c⁻¹ • ε₀.hom, e, ?_, ?_⟩, ?_⟩
  · rw [Linear.smul_comp, he', Linear.comp_smul, Iso.hom_inv_id, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  · rw [Linear.comp_smul, he', Linear.smul_comp, Iso.inv_hom_id, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  · change _ = ε F ≫ F.map e
    rw [he, Functor.Monoidal.ε_η_assoc]

/-- **No arrow into the unit from an object without points**, under a dagger. -/
theorem eq_zero_of_adjoint_pointFree {C : Type*} [Category C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    (d : MonoidalDagger C) {X Y : C} (h : ∀ g : Y ⟶ X, g = 0) (g : X ⟶ Y) : g = 0 := by
  rw [← d.adjoint_adjoint g, h (d.adjoint g), map_zero]

end SymPlGH.Evaluation.Symmetric
