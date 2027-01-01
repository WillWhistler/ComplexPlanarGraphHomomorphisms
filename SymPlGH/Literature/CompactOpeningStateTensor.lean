module

public import SymPlGH.Literature.CompactOpeningMonoidal
public import SymPlGH.Literature.CompactOpeningSectorStates
public import SymPlGH.Literature.CompactOpeningDaggerStructure

/-!
# Tensor products of sector states

The tensor product of two sector states in the compact opening is the sector state of the tensor
product vector, followed by the comparison map of the central image (`tensorArrow_sectorState`).
The sector leg of the second state passes the first output by its half-braiding, which the braided
coefficient functor identifies with the image of the symmetry; the braided fibre returns the
vector to its order.
-/

@[expose] public section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe uS vS uC vC

variable {S : Type uS} [Category.{vS} S] [MonoidalCategory S] [BraidedCategory S]
variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable (J : S ⥤ Center C) [J.Braided] {F : S ⥤ ModuleCat.{0} ℂ} [F.LaxBraided]

local notation "IC" => centralImage J

omit [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The half-braiding of a central image is the image of the symmetry. -/
theorem δ_centralPassage (A B : S) :
    δ (IC) B A ≫ (centralPassage J B ((IC).obj A)).hom = (IC).map (β_ B A).hom ≫ δ (IC) A B := by
  have e : J.map (β_ B A).hom ≫ δ J A B = δ J B A ≫ (β_ (J.obj B) (J.obj A)).hom := by
    rw [Functor.map_braiding, Category.assoc, Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id]
  have e2 := congrArg (fun f => (Center.forget C).map f) e
  simp only [Functor.map_comp] at e2
  simp only [Functor.OplaxMonoidal.comp_δ, Center.forget_δ, Functor.comp_map]
  erw [Category.comp_id, Category.comp_id]
  exact e2.symm

/-- **The tensor product of two sector states.** -/
theorem tensorArrow_sectorState (A B : S) (x : F.obj A) (y : F.obj B) :
    comp (source (λ_ (𝟙_ C)).inv) (tensorArrow J (sectorState (I := IC) A x) (sectorState B y)) =
      comp (sectorState (A ⊗ B) (μ F A B (x ⊗ₜ[ℂ] y))) (source (δ (IC) A B)) := by
  have hμ : μ F A B (x ⊗ₜ[ℂ] y) = F.map (β_ B A).hom (μ F B A (y ⊗ₜ[ℂ] x)) := by
    have h := congrArg (fun f => f.hom (y ⊗ₜ[ℂ] x)) (Functor.LaxBraided.braided (F := F) B A)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
      ModuleCat.MonoidalCategory.braiding_hom_apply] at h
    exact h.symm
  simp only [sectorState]
  rw [tensorArrow_of, comp_of_source, hμ, ← of_balance, compPure, comp_source_of]
  congr 1
  have P := δ_centralPassage J A B
  simp only [compositionCoefficient, rightCoefficient, leftCoefficient, leftRoute]
  rw [rightUnitor_naturality_assoc, ← P]
  monoidal

section

/-- The monoidal structure on `Opened (IC) F`. -/
noncomputable local instance stateTensorMonoidal : MonoidalCategory (Opened (IC) F) := monoidalOpened J F

/-- Two endomorphisms of the unit: their tensor product, read through the left unitor, is their
composite. -/
theorem unit_tensorArrow (a b : Hom (IC) F (𝟙_ C) (𝟙_ C)) :
    comp (comp (source (λ_ (𝟙_ C)).inv) (tensorArrow J a b)) (source (λ_ (𝟙_ C)).hom) =
      comp a b := by
  let U := 𝟙_ (Opened (IC) F)
  let a' : U ⟶ U := a
  let b' : U ⟶ U := b
  change ((λ_ U).inv ≫ (a' ⊗ₘ b')) ≫ (λ_ U).hom = a' ≫ b'
  rw [Category.assoc, tensorHom_def, Category.assoc, leftUnitor_naturality, ← Category.assoc, ← Category.assoc,
    Category.assoc (λ_ _).inv, unitors_equal, unitors_inv_equal, rightUnitor_naturality,
    Iso.inv_hom_id_assoc]

end

section Dagger

variable [Preadditive S] [Linear ℂ S] [RightRigidCategory S] {dS : MonoidalDagger S}
  {d : MonoidalDagger C}

/-- The monoidal structure on `Opened (IC) F`. -/
noncomputable local instance stateTensorDaggerMonoidal : MonoidalCategory (Opened (IC) F) :=
  monoidalOpened J F

/-- The coend adjoint of a tensor product of arrows is the tensor product of the adjoints. -/
theorem daggerOpened_tensorArrow (K : DaggerFibre dS d (IC) F)
    (passageUnitary : ∀ (A : S) (X : C),
      d.adjoint (centralPassage J A X).hom = (centralPassage J A X).inv) {X Y Z W : C} (a : Hom (IC) F X Y) (b : Hom (IC) F Z W) :
    K.daggerOpened.adjoint (tensorArrow J a b) =
      tensorArrow J (F := F) (K.daggerOpened.adjoint a) (K.daggerOpened.adjoint b) := by
  let M := daggerMonoidalOpened K passageUnitary
  let x : Opened (IC) F := X
  let y : Opened (IC) F := Y
  let z : Opened (IC) F := Z
  let w : Opened (IC) F := W
  let a' : x ⟶ y := a
  let b' : z ⟶ w := b
  change M.adjoint (a' ⊗ₘ b') = M.adjoint a' ⊗ₘ M.adjoint b'
  rw [tensorHom_def, M.adjoint_comp, M.adjoint_whiskerLeft, M.adjoint_whiskerRight,
    ← tensorHom_def']

end Dagger

end SymPlGH.CompactOpening
