module

public import SymPlGH.Literature.NeutralReconstructionFibreDagger

/-!
# The tensorator in normalized fibre coordinates

The transported evaluation of a product pairs the two original
evaluations. With the conjugation reversal law this is precisely the
orthonormal-column identity for the tensorator.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.NeutralReconstruction.CoordinateAlgebra

open CategoryTheory MonoidalCategory Matrix
open Functor.LaxMonoidal (ε μ)
open Functor.OplaxMonoidal (η δ)
open scoped TensorProduct

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [Linear ℂ C]
variable {F : C ⥤ ModuleCat.{0} ℂ} [F.Monoidal] {dC : ComplexDagger C}

private def nestedEvaluation {A : Type*} [Category* A] [MonoidalCategory A] {X X' Y Y' : A}
    (x : X' ⊗ X ⟶ 𝟙_ A) (y : Y' ⊗ Y ⟶ 𝟙_ A) : (Y' ⊗ X') ⊗ (X ⊗ Y) ⟶ 𝟙_ A :=
  (α_ Y' X' (X ⊗ Y)).hom ≫ Y' ◁ ((α_ X' X Y).inv ≫ x ▷ Y ≫ (λ_ Y).hom) ≫ y

omit [Preadditive C] [Linear ℂ C] in
private theorem cap_tensor_source (X Y : C) :
    ((rightDualTensorIso X Y).inv ▷ (X ⊗ Y)) ≫ ε_ (X ⊗ Y) ((X ⊗ Y)ᘁ) =
      nestedEvaluation (ε_ X (Xᘁ)) (ε_ Y (Yᘁ)) := by
  refine (@rightAdjointMate_comp_evaluation C _ _ (X ⊗ Y) (X ⊗ Y)
    (RightRigidCategory.rightDual (X ⊗ Y))
    { rightDual := (Yᘁ) ⊗ (Xᘁ), exact := ExactPairing.tensor } (𝟙 _)).trans ?_
  change ((Yᘁ) ⊗ (Xᘁ)) ◁ 𝟙 (X ⊗ Y) ≫
    (ExactPairing.tensor (X₁ := X) (X₂ := Y) (Y₁ := Xᘁ) (Y₂ := Yᘁ)).evaluation = _
  rw [whiskerLeft_id, Category.id_comp]
  change (𝟙 _ ⊗≫ (Yᘁ : C) ◁ (ε_ X (Xᘁ) ▷ Y) ⊗≫ ε_ Y (Yᘁ)) = _
  simp only [nestedEvaluation, monoidalComp, whiskerLeft_comp]
  monoidal

omit [RightRigidCategory C] [Preadditive C] [Linear ℂ C] in
private theorem transport_nestedEvaluation {X X' Y Y' : C}
    (x : X' ⊗ X ⟶ 𝟙_ C) (y : Y' ⊗ Y ⟶ 𝟙_ C) :
    (μ F Y' X' ⊗ₘ μ F X Y) ≫ CompactOpening.transportedCap (I := F) (nestedEvaluation x y) =
      nestedEvaluation (CompactOpening.transportedCap (I := F) x) (CompactOpening.transportedCap (I := F) y) := by
  simp only [nestedEvaluation, CompactOpening.transportedCap, F.map_comp, Functor.Monoidal.map_associator,
    Functor.Monoidal.map_associator_inv, Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerRight,
    Functor.Monoidal.map_leftUnitor]
  rw [tensorHom_def']
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc, Functor.Monoidal.μ_δ_assoc,
    Functor.Monoidal.whiskerRight_μ_δ_assoc, Functor.Monoidal.whiskerLeft_μ_δ_assoc]
  rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, Functor.Monoidal.whiskerLeft_μ_δ,
    whiskerLeft_id, Category.id_comp]

omit [Preadditive C] [Linear ℂ C] in
/-- The transported evaluation of a tensor product is the product of
the two original evaluations on simple fibre vectors. -/
theorem fibreCap_tensor (X Y : C) (p : F.obj (Xᘁ)) (q : F.obj (Yᘁ)) (x : F.obj X) (y : F.obj Y) :
    CompactOpening.fibreCap (F := F) (ε_ (X ⊗ Y) ((X ⊗ Y)ᘁ))
      (F.map (rightDualTensorIso X Y).inv (μ F (Yᘁ) (Xᘁ) (q ⊗ₜ[ℂ] p))) (μ F X Y (x ⊗ₜ[ℂ] y)) =
      CompactOpening.fibreCap (F := F) (ε_ X (Xᘁ)) p x * CompactOpening.fibreCap (F := F) (ε_ Y (Yᘁ)) q y := by
  have mapCap : (((μ F (Yᘁ) (Xᘁ) ≫ F.map (rightDualTensorIso X Y).inv) ⊗ₘ μ F X Y)) ≫
      CompactOpening.transportedCap (I := F) (ε_ (X ⊗ Y) ((X ⊗ Y)ᘁ)) =
      nestedEvaluation (CompactOpening.transportedCap (I := F) (ε_ X (Xᘁ)))
        (CompactOpening.transportedCap (I := F) (ε_ Y (Yᘁ))) := by
    rw [← transport_nestedEvaluation]
    simp only [CompactOpening.transportedCap, ← cap_tensor_source X Y]
    rw [show ((μ F (Yᘁ) (Xᘁ) ≫ F.map (rightDualTensorIso X Y).inv) ⊗ₘ μ F X Y) =
        (μ F (Yᘁ) (Xᘁ) ⊗ₘ μ F X Y) ≫ (F.map (rightDualTensorIso X Y).inv ▷ F.obj (X ⊗ Y)) by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]]
    simp only [Category.assoc, Functor.LaxMonoidal.μ_natural_left_assoc, ← F.map_comp_assoc]
  have value := congrArg (fun t : (F.obj (Yᘁ) ⊗ F.obj (Xᘁ)) ⊗ (F.obj X ⊗ F.obj Y) ⟶ 𝟙_ (ModuleCat.{0} ℂ) =>
    (t ((q ⊗ₜ[ℂ] p) ⊗ₜ[ℂ] (x ⊗ₜ[ℂ] y)) : ℂ)) mapCap
  let e := CompactOpening.transportedCap (I := F) (ε_ Y (Yᘁ))
  let a : ℂ := CompactOpening.fibreCap (F := F) (ε_ X (Xᘁ)) p x
  change _ = e.hom (q ⊗ₜ[ℂ] (a • y)) at value
  rw [TensorProduct.tmul_smul, map_smul] at value
  exact value

variable (H : DualConjugation F dC) {d : C → ℕ} (B : ∀ X, Module.Basis (Fin (d X)) ℂ (F.obj X))
variable (contracts : ∀ (X : C) (i j : Fin (d X)),
  CompactOpening.fibreCap (F := F) (ε_ X (Xᘁ)) (H.conjugate X (B X i)) (B X j) = if i = j then 1 else 0)

section Unit

variable (Dg : MonoidalDagger C) (V : DualConjugation F Dg.toComplexDagger)
variable (caps : ∀ (X : C) (i j : Fin (d X)),
  CompactOpening.fibreCap (F := F) (ε_ X (Xᘁ)) (V.conjugate X (B X i)) (B X j) = if i = j then 1 else 0)

local notation "U" => 𝟙_ C

local instance (priority := 2000) : HasRightDual U := RightRigidCategory.rightDual U

end Unit

end SymPlGH.NeutralReconstruction.CoordinateAlgebra
