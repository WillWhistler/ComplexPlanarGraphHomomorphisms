module

public import SymPlGH.Literature.CompactOpeningWhiskering
public import SymPlGH.Literature.CompactOpeningMonoidal
public import SymPlGH.Literature.CompactOpeningFunctor

/-!
# An opened point passes the half-braiding of its sector

See Theorem 17.5 and Section 17. In the opening of a category along a central functor `J` with a
fibre `F`, the opened point
of a vector `x` of the fibre of a sector `A` is the arrow of `A` with the right unitor as coefficient (the sector
state of `x`). It passes the half-braiding of `A` past every object literally (`openedSector_passes_central`): the
coefficient of the left whisker routes the sector leg through the half-braiding, and the unitors of the two sides
agree by coherence (`central_unit_coherence`). No braiding of the ambient category is used. A change of ambient
along a monoidal functor carries the coefficient of the sector state to that of the sector state followed by the
comparison of the sector images (`mapCoefficient_rightUnitor`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory SymPlGH.CompactOpening

universe uS vS uC vC

/-- The right unitors carry a map `A ⊗ W ⟶ W ⊗ A` past the unit. -/
theorem central_unit_coherence {C : Type uC} [Category.{vC} C] [MonoidalCategory C] {A W : C}
    (c : A ⊗ W ⟶ W ⊗ A) :
    (A ◁ (ρ_ W).inv) ≫ (α_ A W (𝟙_ C)).inv ≫ (c ▷ 𝟙_ C) ≫ (α_ W A (𝟙_ C)).hom ≫ (W ◁ (ρ_ A).hom) = c := by
  calc (A ◁ (ρ_ W).inv) ≫ (α_ A W (𝟙_ C)).inv ≫ (c ▷ 𝟙_ C) ≫ (α_ W A (𝟙_ C)).hom ≫ (W ◁ (ρ_ A).hom)
      = (ρ_ (A ⊗ W)).inv ≫ (c ▷ 𝟙_ C) ≫ (ρ_ (W ⊗ A)).hom := by
        rw [rightUnitor_tensor_inv, rightUnitor_tensor_hom]
        simp only [Category.assoc]
    _ = c := by
        rw [rightUnitor_naturality, Iso.inv_hom_id_assoc]

section Central

variable {S : Type uS} [Category.{vS} S] [MonoidalCategory S] [BraidedCategory S]
variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable (J : S ⥤ Center C) [J.Braided] {F : S ⥤ ModuleCat.{0} ℂ} [F.LaxBraided]

/-- **An opened point passes the half-braiding of its sector literally**, as arrows of the opening: for the
opened point `p = of A ρ x` of a vector `x` of the fibre of `A`, `(p ▷ W) ≫ c_(A,W) = (λ_W ≫ ρ_W⁻¹) ≫ (W ◁ p)`. -/
theorem openedSector_passes_central (A : S) (x : F.obj A) (W : C) :
    comp (rightWhisker W (of (I := centralImage J) A (ρ_ ((centralImage J).obj A)).hom x))
        (source (I := centralImage J) (F := F) (centralPassage J A W).hom) =
      comp (source (I := centralImage J) (F := F) ((λ_ W).hom ≫ (ρ_ W).inv))
        (leftWhisker J W (of (I := centralImage J) A (ρ_ ((centralImage J).obj A)).hom x)) := by
  rw [rightWhisker_of, comp_of_source, leftWhisker_of, comp_source_of]
  congr 1
  simp only [leftCoefficient, leftRoute, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [central_unit_coherence, ← Category.assoc, ← MonoidalCategory.triangle, Iso.inv_hom_id_assoc]

end Central

section Change

universe uD vD

variable {S : Type uS} [Category.{vS} S] [MonoidalCategory S]
variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {D : Type uD} [Category.{vD} D] [MonoidalCategory D] [Preadditive D] [Linear ℂ D]
  [MonoidalPreadditive D] [MonoidalLinear ℂ D]
variable {I : S ⥤ C} [I.Monoidal] {I' : S ⥤ D} [I'.Monoidal]
variable (K : C ⥤ D) [K.Monoidal] [K.Additive] [K.Linear ℂ] (τ : I' ≅ I ⋙ K)
variable {F : S ⥤ ModuleCat.{0} ℂ} [F.LaxMonoidal]

/-- **A change of ambient carries the coefficient of a sector state to the coefficient of the sector state**
followed by the comparison of the sector images: `(1 ◁ ε) ≫ K(ρ ≫ c) = ρ ≫ τ_A ≫ K c`. -/
theorem mapCoefficient_rightUnitor (A : S) {Y : C} (c : I.obj A ⟶ Y) :
    (I'.obj A ◁ Functor.LaxMonoidal.ε K) ≫ mapCoefficient K τ ((ρ_ (I.obj A)).hom ≫ c) =
      (ρ_ (I'.obj A)).hom ≫ τ.hom.app A ≫ K.map c := by
  have hr := Functor.LaxMonoidal.right_unitality (F := K) (I.obj A)
  simp only [mapCoefficient, Functor.map_comp]
  rw [whisker_exchange_assoc]
  change τ.hom.app A ▷ 𝟙_ D ≫ K.obj (I.obj A) ◁ Functor.LaxMonoidal.ε K ≫
    Functor.LaxMonoidal.μ K (I.obj A) (𝟙_ C) ≫ K.map (ρ_ (I.obj A)).hom ≫ K.map c = _
  rw [← reassoc_of% hr, ← Category.assoc, rightUnitor_naturality, Category.assoc]

end Change

end SymPlGH.Evaluation.Symmetric
