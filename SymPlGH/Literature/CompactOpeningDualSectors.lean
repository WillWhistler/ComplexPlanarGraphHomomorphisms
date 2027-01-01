module

public import SymPlGH.Literature.CompactOpeningTrivialSector
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# The trivial summand of paired simple sectors

The snake equations and Schur's lemma give the trivial-sector contraction
rules used by the positive expectation. All Hom-space arguments occur
in the sector category. The ambient category can have additional arrows.
-/

@[expose] public section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory

universe uS vS uJ

variable {S : Type uS} [Category.{vS} S] [MonoidalCategory S] [Preadditive S] [Linear ℂ S]
  [MonoidalPreadditive S] [MonoidalLinear ℂ S]

/-- Bending the coevaluation leg with the snake equations. -/
def unitPairHom (A B D : S) [ExactPairing D A] : (𝟙_ S ⟶ D ⊗ B) ≃ₗ[ℂ] (A ⟶ B) where
  toFun f := (ρ_ A).inv ≫ (tensorLeftHomEquiv (𝟙_ S) D A B).symm f
  invFun f := tensorLeftHomEquiv (𝟙_ S) D A B ((ρ_ A).hom ≫ f)
  left_inv f := by
    simp only [Iso.hom_inv_id_assoc, Equiv.apply_symm_apply]
  right_inv f := by
    simp only [Equiv.symm_apply_apply, Iso.inv_hom_id_assoc]
  map_add' f g := by simp [tensorLeftHomEquiv, Preadditive.comp_add]
  map_smul' r f := by simp [tensorLeftHomEquiv]

/-- The unit pair map of the coevaluation is the identity. -/
@[simp]
theorem unitPairHom_coevaluation (A D : S) [ExactPairing D A] :
    unitPairHom A A D (η_ D A) = 𝟙 A := by
  have h := tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft
    (Y := D) (Y' := A) (Z := A) (𝟙 A)
  simp only [whiskerLeft_id, Category.comp_id] at h
  change (ρ_ A).inv ≫ (tensorLeftHomEquiv _ _ _ _).symm (η_ D A) = 𝟙 A
  rw [h, Iso.inv_hom_id]

variable {J : Type uJ} {γ : J → S}

/-- A pair formed from the dual of `k` and a different simple has zero
trivial-sector coefficient. -/
theorem dualPair_hom_zero (D : SectorDecomposition γ) {k l i : J} (hUnit : γ i ≅ 𝟙_ S)
    (hkl : k ≠ l) (dual : S) [ExactPairing dual (γ k)]
    (u : γ i ⟶ dual ⊗ γ l) : u = 0 := by
  have h : hUnit.inv ≫ u = 0 := by
    apply (unitPairHom (γ k) (γ l) dual).injective
    rw [map_zero]
    exact D.hom_zero k l hkl _
  apply (cancel_epi hUnit.inv).mp
  simpa only [Limits.comp_zero] using h

/-- The unit intertwiners into a dual pair are spanned by its cup. -/
theorem dualPair_hom_scalar (D : SectorDecomposition γ) {k i : J} (hUnit : γ i ≅ 𝟙_ S)
    (dual : S) [ExactPairing dual (γ k)] (u : γ i ⟶ dual ⊗ γ k) :
    ∃ r : ℂ, u = r • (hUnit.hom ≫ η_ dual (γ k)) := by
  obtain ⟨r, hr⟩ := D.hom_scalar k (unitPairHom (γ k) (γ k) dual (hUnit.inv ≫ u))
  refine ⟨r, (cancel_epi hUnit.inv).mp ?_⟩
  apply (unitPairHom (γ k) (γ k) dual).injective
  rw [hr]
  simp [← Category.assoc]

/-- A cap normalized to send the cup to the identity gives the full unit
resolution for the dual pair. -/
theorem dualPair_unit_resolution (D : SectorDecomposition γ) {k i : J} (hUnit : γ i ≅ 𝟙_ S)
    (dual : S) [ExactPairing dual (γ k)]
    (cap : dual ⊗ γ k ⟶ 𝟙_ S) (hcap : η_ dual (γ k) ≫ cap = 𝟙 _)
    (u : γ i ⟶ dual ⊗ γ k) :
    u ≫ (cap ≫ hUnit.inv) ≫ (hUnit.hom ≫ η_ dual (γ k)) = u := by
  obtain ⟨r, rfl⟩ := dualPair_hom_scalar D hUnit dual u
  simp only [Linear.smul_comp, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc (η_ dual (γ k)), hcap, Category.id_comp]

end SymPlGH.CompactOpening
