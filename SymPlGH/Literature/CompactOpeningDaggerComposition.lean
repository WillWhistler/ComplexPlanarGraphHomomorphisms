module

public import SymPlGH.Literature.CompactOpeningDagger

/-!
# Reversal of composition by the compact-opening adjoint

The evaluation of a tensor product closes the inner sector first.
This is the coefficient identity needed to reverse the product,
using the tensor comparison of the conjugate fibre coordinates.
-/

@[expose] public section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal (μ)
open Functor.OplaxMonoidal (η δ)
open scoped TensorProduct

universe uS vS uC vC

variable {S : Type uS} [Category.{vS} S] [MonoidalCategory S] [RightRigidCategory S]
variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C]
variable {I : S ⥤ C} [I.Monoidal]

private def nestedCap {T : Type*} [Category* T] [MonoidalCategory T] {A A' B B' : T}
    (b : B' ⊗ B ⟶ 𝟙_ T) (a : A' ⊗ A ⟶ 𝟙_ T) :
    (A' ⊗ B') ⊗ (B ⊗ A) ⟶ 𝟙_ T :=
  (α_ A' B' (B ⊗ A)).hom ≫
    A' ◁ ((α_ B' B A).inv ≫ b ▷ A ≫ (λ_ A).hom) ≫ a

omit [RightRigidCategory S] in
private theorem transportedCap_nested {A A' B B' : S} (b : B' ⊗ B ⟶ 𝟙_ S) (a : A' ⊗ A ⟶ 𝟙_ S) :
    (μ I A' B' ⊗ₘ μ I B A) ≫ transportedCap (nestedCap b a) =
      nestedCap (transportedCap b) (transportedCap a) := by
  simp only [nestedCap, transportedCap, I.map_comp, Functor.Monoidal.map_associator,
    Functor.Monoidal.map_associator_inv, Functor.Monoidal.map_whiskerLeft,
    Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_leftUnitor]
  rw [tensorHom_def']
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc, Functor.Monoidal.μ_δ_assoc,
    Functor.Monoidal.whiskerRight_μ_δ_assoc, Functor.Monoidal.whiskerLeft_μ_δ_assoc]
  rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, Functor.Monoidal.whiskerLeft_μ_δ,
    whiskerLeft_id, Category.id_comp]

private theorem evaluation_tensor_read (B A : S) :
    ((rightDualTensorIso B A).inv ▷ (B ⊗ A)) ≫ ε_ (B ⊗ A) ((B ⊗ A)ᘁ) =
      nestedCap (ε_ B (Bᘁ)) (ε_ A (Aᘁ)) := by
  refine (@rightAdjointMate_comp_evaluation S _ _ (B ⊗ A) (B ⊗ A)
    (RightRigidCategory.rightDual (B ⊗ A))
    { rightDual := (Aᘁ) ⊗ (Bᘁ), exact := ExactPairing.tensor } (𝟙 _)).trans ?_
  change ((Aᘁ) ⊗ (Bᘁ)) ◁ 𝟙 (B ⊗ A) ≫
    (ExactPairing.tensor (X₁ := B) (X₂ := A) (Y₁ := Bᘁ) (Y₂ := Aᘁ)).evaluation = _
  rw [whiskerLeft_id, Category.id_comp]
  change (𝟙 _ ⊗≫ (Aᘁ : S) ◁ (ε_ B (Bᘁ) ▷ A) ⊗≫ ε_ A (Aᘁ)) = _
  simp only [nestedCap, monoidalComp, whiskerLeft_comp]
  monoidal

private theorem transportedCap_tensor (B A : S) :
    (((μ I (Aᘁ) (Bᘁ) ≫ I.map (rightDualTensorIso B A).inv) ⊗ₘ μ I B A)) ≫
        transportedCap (ε_ (B ⊗ A) ((B ⊗ A)ᘁ)) =
      nestedCap (transportedCap (ε_ B (Bᘁ))) (transportedCap (ε_ A (Aᘁ))) := by
  rw [← transportedCap_nested (I := I)]
  simp only [transportedCap, ← evaluation_tensor_read B A]
  rw [show ((μ I (Aᘁ) (Bᘁ) ≫ I.map (rightDualTensorIso B A).inv) ⊗ₘ μ I B A) =
      (μ I (Aᘁ) (Bᘁ) ⊗ₘ μ I B A) ≫ (I.map (rightDualTensorIso B A).inv ▷ I.obj (B ⊗ A)) by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]]
  simp only [Category.assoc, Functor.LaxMonoidal.μ_natural_left_assoc, ← I.map_comp_assoc]

variable [Preadditive S] [Linear ℂ S] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {F : S ⥤ ModuleCat.{0} ℂ} [F.LaxMonoidal] {dS : ComplexDagger S}
variable (d : MonoidalDagger C) (V : ConjugateFibre F dS)
  (preserves : ∀ {A B : S} (f : A ⟶ B), d.adjoint (I.map f) = I.map (dS.adjoint f))
  (tensorUnitary : ∀ B A, d.adjoint (δ I B A) = μ I B A)

variable {X Y Z : C}

include tensorUnitary in
omit [Preadditive S] [Linear ℂ S] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
private theorem adjoint_composition_coefficient {A B : S}
    (s : I.obj A ⊗ X ⟶ Y) (t : I.obj B ⊗ Y ⟶ Z) :
    (I.map (rightDualTensorIso B A).inv ▷ Z) ≫
        capCoefficient (ε_ (B ⊗ A) ((B ⊗ A)ᘁ)) (d.adjoint (compositionCoefficient s t)) =
      compositionCoefficient (capCoefficient (ε_ B (Bᘁ)) (d.adjoint t))
        (capCoefficient (ε_ A (Aᘁ)) (d.adjoint s)) := by
  let b := transportedCap (I := I) (ε_ B (Bᘁ))
  let a := transportedCap (I := I) (ε_ A (Aᘁ))
  let m := μ I (Aᘁ) (Bᘁ) ≫ I.map (rightDualTensorIso B A).inv
  let u := d.adjoint t
  let v := d.adjoint s
  apply (cancel_epi (μ I (Aᘁ) (Bᘁ) ▷ Z)).mp
  simp only [compositionCoefficient, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight,
    d.adjoint_associator, tensorUnitary, capCoefficient, Category.assoc, Functor.Monoidal.whiskerRight_μ_δ_assoc]
  rw [← comp_whiskerRight_assoc]
  change (m ▷ Z) ≫ _ = _
  calc
    _ = 𝟙 _ ⊗≫ (m ▷ Z ≫ I.obj ((B ⊗ A)ᘁ) ◁ (u ≫ I.obj B ◁ v)) ⊗≫
        ((I.obj ((B ⊗ A)ᘁ) ◁ μ I B A ≫ transportedCap (I := I) (ε_ (B ⊗ A) ((B ⊗ A)ᘁ))) ▷ X) ⊗≫ 𝟙 _ := by
      simp only [monoidalComp, comp_whiskerRight, whiskerLeft_comp, Category.assoc, u, v]
      monoidal
    _ = 𝟙 _ ⊗≫ ((I.obj (Aᘁ) ⊗ I.obj (Bᘁ)) ◁ (u ≫ I.obj B ◁ v)) ⊗≫
        (((m ⊗ₘ μ I B A) ≫ transportedCap (I := I) (ε_ (B ⊗ A) ((B ⊗ A)ᘁ))) ▷ X) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange m (u ≫ I.obj B ◁ v), tensorHom_def]
      simp only [monoidalComp, comp_whiskerRight]
      monoidal
    _ = 𝟙 _ ⊗≫ (I.obj (Aᘁ) ⊗ I.obj (Bᘁ)) ◁ u ⊗≫
        I.obj (Aᘁ) ◁ (((I.obj (Bᘁ) ⊗ I.obj B) ◁ v) ≫ b ▷ (I.obj A ⊗ X)) ⊗≫ (a ▷ X) ⊗≫ 𝟙 _ := by
      simp only [m, transportedCap_tensor, nestedCap, monoidalComp, comp_whiskerRight, whiskerLeft_comp, b, a]
      monoidal
    _ = _ := by
      rw [whisker_exchange]
      simp only [monoidalComp, whiskerLeft_comp, u, v, b, a]
      monoidal

include tensorUnitary in
/-- The descended adjoint reverses composition once conjugation takes
tensor coordinates to the reversed tensor product in the right dual. -/
theorem openedAdjoint_comp
    (tensorVector : ∀ (A B : S) (x : F.obj A) (y : F.obj B),
      V.conjugate (B ⊗ A) (μ F B A (y ⊗ₜ[ℂ] x)) =
        F.map (rightDualTensorIso B A).inv (μ F (Aᘁ) (Bᘁ) (V.conjugate A x ⊗ₜ[ℂ] V.conjugate B y)))
    (f : Hom I F X Y) (g : Hom I F Y Z) :
    openedAdjoint d V preserves (comp f g) = comp (openedAdjoint d V preserves g) (openedAdjoint d V preserves f) := by
  induction f using hom_induction with
  | zero => simp
  | add f f' hf hf' => simp only [map_add, LinearMap.add_apply, hf, hf']
  | pure A s x =>
    induction g using hom_induction with
    | zero => simp
    | add g g' hg hg' => simp only [map_add, LinearMap.add_apply, hg, hg']
    | pure B t y =>
      simp only [comp_of, compPure, openedAdjoint_of, tensorVector]
      rw [← of_balance (rightDualTensorIso B A).inv, adjoint_composition_coefficient d tensorUnitary]

end SymPlGH.CompactOpening
