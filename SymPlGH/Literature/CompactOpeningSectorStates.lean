module

public import SymPlGH.Literature.CompactOpeningContraction
public import SymPlGH.Literature.CompactOpeningWhiskering

/-!
# Canonical sector states and their cap pairing

Every pure arrow factors through the canonical state of its fibre
vector. The cap product of two such states is the original unit scalar
given by contraction in the fibre. These are the relations used for
the bound on the algebraic opening in Section 17.
-/

@[expose] public section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal (ε μ)
open Functor.OplaxMonoidal (η δ)
open scoped TensorProduct

universe uS vS uC vC

variable {S : Type uS} [Category.{vS} S] [MonoidalCategory S]
variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {I : S ⥤ C} [I.Monoidal] {F : S ⥤ ModuleCat.{0} ℂ} [F.Monoidal]

/-- The canonical arrow from the unit carrying a fibre vector. -/
noncomputable def sectorState (A : S) (v : F.obj A) : Hom I F (𝟙_ C) (I.obj A) :=
  of A (ρ_ (I.obj A)).hom v

/-- A pure arrow factors through the right whisker of its sector state. -/
theorem of_factor_through_state {A : S} {X Y : C} (s : I.obj A ⊗ X ⟶ Y) (v : F.obj A) :
    comp (comp (source ((λ_ X).inv)) (rightWhisker X (sectorState A v))) (source s) = of A s v := by
  rw [sectorState, rightWhisker_of, comp_source_of, comp_of_source]
  congr 1
  rw [← triangle_assoc_comp_right_inv_assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight]
  simp only [Iso.inv_hom_id, id_whiskerRight, Category.id_comp]

/-- The cap costate determined by a vector in the paired sector. -/
noncomputable def sectorCostate {A B : S} (cap : A ⊗ B ⟶ 𝟙_ S) (v : F.obj A) :
    Hom I F (I.obj B) (𝟙_ C) := of A (μ I A B ≫ I.map cap ≫ η I) v

private theorem sector_cap_coefficient {A B : S} (cap : A ⊗ B ⟶ 𝟙_ S) :
    compositionCoefficient (ρ_ (I.obj B)).hom (μ I A B ≫ I.map cap ≫ η I) =
      (I.map cap ▷ (𝟙_ C)) ≫ sourceCoefficient (𝟙 (𝟙_ C)) := by
  simp only [compositionCoefficient, sourceCoefficient, Category.comp_id]
  rw [← rightUnitor_tensor_hom_assoc, rightUnitor_naturality_assoc,
    Functor.Monoidal.δ_μ_assoc, ← rightUnitor_naturality_assoc,
    ← rightUnitor_naturality, unitors_equal]

private theorem fibreCap_unit {A B : S} (cap : A ⊗ B ⟶ 𝟙_ S) (a : F.obj A) (b : F.obj B) :
    F.map cap (μ F A B (a ⊗ₜ[ℂ] b)) = fibreCap cap a b • ε F (1 : ℂ) := by
  let x := F.map cap (μ F A B (a ⊗ₜ[ℂ] b))
  change x = (η F x : ℂ) • ε F (1 : ℂ)
  have h := (ε F).hom.map_smul (η F x : ℂ) (1 : ℂ)
  rw [smul_eq_mul, mul_one] at h
  change (η F ≫ ε F) x = (η F x : ℂ) • ε F (1 : ℂ) at h
  rw [Functor.Monoidal.η_ε] at h
  exact h

/-- The two canonical arrows pair to the original scalar, before taking
the trivial-sector expectation. -/
theorem sectorState_comp_costate {A B : S} (cap : A ⊗ B ⟶ 𝟙_ S) (a : F.obj A) (b : F.obj B) :
    comp (sectorState (I := I) B b) (sectorCostate cap a) = source (fibreCap cap a b • 𝟙 (𝟙_ C)) := by
  rw [sectorState, sectorCostate, comp_of, compPure, sector_cap_coefficient, of_balance,
    fibreCap_unit, of_smul_right, source_smul]
  rfl

end SymPlGH.CompactOpening
