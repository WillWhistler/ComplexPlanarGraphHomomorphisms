module

public import SymPlGH.Literature.CompactOpeningComposition
public import SymPlGH.Literature.CompactOpeningSectors

/-!
# The trivial-sector projection of the compact opening

The projection is defined on the coend through its irreducible-sector
coordinates. It is a left inverse of the source inclusion on every hom
space, including the original scalar endomorphisms of the unit.
-/

@[expose] public section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal (ε)
open Functor.OplaxMonoidal (η)
open scoped Classical DirectSum TensorProduct

universe uS vS uC vC uJ

variable {S : Type uS} [Category.{vS} S] [MonoidalCategory S] [Preadditive S] [Linear ℂ S]
variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {I : S ⥤ C} [I.Monoidal] [I.Additive] [I.Linear ℂ]
  {F : S ⥤ ModuleCat.{0} ℂ} [F.Monoidal] [F.Additive] [F.Linear ℂ]
variable {J : Type uJ} {γ : J → S} {i : J} {X Y : C}

/-- The linear map reading a coefficient on a sector isomorphic to the unit as a morphism `X ⟶ Y`. -/
def unitCoefficientMap (h : γ i ≅ 𝟙_ S) : (I.obj (γ i) ⊗ X ⟶ Y) →ₗ[ℂ] (X ⟶ Y) :=
  Linear.leftComp ℂ Y ((λ_ X).inv ≫ (ε I ≫ I.map h.inv) ▷ X)

/-- The linear map reading the fibre of a sector isomorphic to the unit as a scalar. -/
def unitFibreMap (h : γ i ≅ 𝟙_ S) : (F.obj (γ i) : Type) →ₗ[ℂ] ℂ :=
  (F.map h.hom ≫ η F).hom

/-- Project onto the unit sector and remove its one-dimensional fibre. -/
noncomputable def expect (D : SectorDecomposition γ) (h : γ i ≅ 𝟙_ S) : Hom I F X Y →ₗ[ℂ] (X ⟶ Y) :=
  (TensorProduct.rid ℂ (X ⟶ Y)).toLinearMap ∘ₗ
    TensorProduct.map (unitCoefficientMap (I := I) h) (unitFibreMap (F := F) h) ∘ₗ
    DirectSum.component ℂ J _ i ∘ₗ readSectors D

/-- The expectation of a term in the unit sector is its unit fibre value times its unit
    coefficient. -/
theorem expect_of_unit (D : SectorDecomposition γ) (h : γ i ≅ 𝟙_ S)
    (s : I.obj (γ i) ⊗ X ⟶ Y) (x : F.obj (γ i)) :
    expect D h (of (γ i) s x) = unitFibreMap h x • unitCoefficientMap h s := by
  simp only [expect, LinearMap.comp_apply, readSectors_of_simple, sectorTerm, DirectSum.component.lof_self,
    TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul]

/-- The expectation of a term in another sector vanishes. -/
theorem expect_of_other (D : SectorDecomposition γ) (h : γ i ≅ 𝟙_ S) {j : J} (hj : j ≠ i)
    (s : I.obj (γ j) ⊗ X ⟶ Y) (x : F.obj (γ j)) : expect D h (of (γ j) s x) = 0 := by
  simp only [expect, LinearMap.comp_apply, readSectors_of_simple, sectorTerm, DirectSum.component.of,
    dite_eq_right hj, map_zero]

/-- Compute the trivial coefficient using any split trivial-sector resolution.
For a tensor product of two irreducibles with no invariant vectors, use
zero maps. For a dual pair, the two maps are the coevaluation and its
dimension-normalized adjoint. -/
theorem expect_of_unit_resolution (D : SectorDecomposition γ) (h : γ i ≅ 𝟙_ S)
    {A : S} (c : γ i ⟶ A) (d : A ⟶ γ i)
    (complete : ∀ u : γ i ⟶ A, u ≫ d ≫ c = u)
    (s : I.obj A ⊗ X ⟶ Y) (x : F.obj A) :
    expect D h (of A s x) = expect D h (of (γ i) ((I.map c ▷ X) ≫ s) (F.map d x)) := by
  let p := d ≫ c
  have hp : expect D h (of A ((I.map p ▷ X) ≫ s) x) = expect D h (of A s x) := by
    rw [of_eq_sum_sectors D A ((I.map p ▷ X) ≫ s) x, of_eq_sum_sectors D A s x, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : D.sector A j = i
    · have hf : D.into A j ≫ p = D.into A j := by
        have hq : γ i = γ (D.sector A j) := congrArg γ hj.symm
        apply (cancel_epi (eqToHom hq)).mp
        simpa only [p, Category.assoc] using complete (eqToHom hq ≫ D.into A j)
      rw [← comp_whiskerRight_assoc, ← I.map_comp, hf]
    · rw [expect_of_other D h hj, expect_of_other D h hj]
  rw [← hp]
  simp only [p, I.map_comp, comp_whiskerRight_assoc]
  rw [of_balance]

/-- The expectation vanishes when there is no unit summand. -/
theorem expect_of_no_unit_summand (D : SectorDecomposition γ) (h : γ i ≅ 𝟙_ S)
    {A : S} (noUnit : ∀ u : γ i ⟶ A, u = 0) (s : I.obj A ⊗ X ⟶ Y) (x : F.obj A) :
    expect D h (of A s x) = 0 := by
  rw [expect_of_unit_resolution D h 0 0 (fun u => by rw [noUnit u]; simp)]
  simp

/-- The expectation of a source morphism is the morphism. -/
@[simp]
theorem expect_source (D : SectorDecomposition γ) (h : γ i ≅ 𝟙_ S) (f : X ⟶ Y) :
    expect D h (source (I := I) (F := F) f) = f := by
  let x := F.map h.inv (ε F (1 : ℂ))
  have hx : F.map h.hom x = ε F (1 : ℂ) := by
    change (F.map h.inv ≫ F.map h.hom) (ε F (1 : ℂ)) = _
    rw [← F.map_comp, h.inv_hom_id, F.map_id]
    rfl
  have hx' : unitFibreMap (F := F) h x = 1 := by
    change η F (F.map h.hom x) = 1
    rw [hx]
    change (ε F ≫ η F) (1 : ℂ) = 1
    rw [Functor.Monoidal.ε_η]
    rfl
  rw [show source (I := I) (F := F) f = of (γ i) ((I.map h.hom ▷ X) ≫ sourceCoefficient f) x by
    rw [of_balance, hx]
    rfl]
  rw [expect_of_unit, hx', one_smul]
  change ((λ_ X).inv ≫ (ε I ≫ I.map h.inv) ▷ X) ≫
    (I.map h.hom ▷ X) ≫ η I ▷ X ≫ (λ_ X).hom ≫ f = f
  simp only [Category.assoc]
  rw [← comp_whiskerRight_assoc, Category.assoc, ← I.map_comp, h.inv_hom_id, I.map_id, Category.comp_id]
  simp only [Functor.Monoidal.whiskerRight_ε_η_assoc, Iso.inv_hom_id_assoc]

/-- The source map is injective. -/
theorem source_injective (D : SectorDecomposition γ) (h : γ i ≅ 𝟙_ S) :
    Function.Injective (source (I := I) (F := F) (X := X) (Y := Y)) :=
  (show Function.LeftInverse (expect (I := I) (F := F) D h) source from expect_source D h).injective

/-- The inclusion of the trivial sector into the compact opening is faithful. -/
theorem inclusion_faithful (D : SectorDecomposition γ) (h : γ i ≅ 𝟙_ S) :
    (inclusion I F).Faithful where
  map_injective := by
    intro X Y f g eq
    exact source_injective (I := I) (F := F) D h eq

end SymPlGH.CompactOpening
