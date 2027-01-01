module

public import SymPlGH.Literature.NeutralReconstructionDualBasis

/-!
# The dagger in normalized fibre coordinates

Transported evaluation pairs the conjugate basis with the original
basis. Naturality for adjoint mates then identifies the source dagger
with conjugate transpose in these coordinates.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.NeutralReconstruction.CoordinateAlgebra

open CategoryTheory MonoidalCategory Matrix
open Functor.LaxMonoidal (μ_natural_left_assoc μ_natural_right_assoc)
open scoped TensorProduct

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [Linear ℂ C]
variable {F : C ⥤ ModuleCat.{0} ℂ} [F.Monoidal] {dC : ComplexDagger C}
variable (H : DualConjugation F dC) {d : C → ℕ} (B : ∀ X, Module.Basis (Fin (d X)) ℂ (F.obj X))
variable (contracts : ∀ (X : C) (i j : Fin (d X)),
  CompactOpening.fibreCap (F := F) (ε_ X (Xᘁ)) (H.conjugate X (B X i)) (B X j) = if i = j then 1 else 0)

include contracts in
private theorem evaluation_dualCoord (X : C) (j : Fin (d X)) (v : F.obj (Xᘁ)) :
    CompactOpening.fibreCap (F := F) (ε_ X (Xᘁ)) v (B X j) = (dualBasis H B X).coord j v := by
  let f : (F.obj (Xᘁ) : Type) →ₗ[ℂ] ℂ :=
    (CompactOpening.transportedCap (I := F) (ε_ X (Xᘁ))).hom ∘ₗ
      (TensorProduct.mk ℂ (F.obj (Xᘁ) : Type) (F.obj X : Type)).flip (B X j)
  have read : f = (dualBasis H B X).coord j := by
    apply (dualBasis H B X).ext
    intro i
    change CompactOpening.fibreCap (F := F) (ε_ X (Xᘁ)) (dualBasis H B X i) (B X j) = _
    have value := contracts X i j
    rw [← dualBasis_apply H B X i] at value
    rw [value, Module.Basis.coord_apply, Module.Basis.repr_self_apply]
  exact congrArg (fun t : (F.obj (Xᘁ) : Type) →ₗ[ℂ] ℂ => t v) read

include contracts in
/-- The evaluation on a conjugated vector is the standard Hermitian pairing
in the normalized fibre coordinates. -/
theorem fibreCap_conjugate_eq_sum (X : C) (v w : F.obj X) :
    CompactOpening.fibreCap (F := F) (ε_ X (Xᘁ)) (H.conjugate X v) w =
      ∑ i, star ((B X).coord i v) * (B X).coord i w := by
  let l : (F.obj X : Type) →ₗ[ℂ] ℂ :=
    (CompactOpening.transportedCap (I := F) (ε_ X (Xᘁ))).hom ∘ₗ
      TensorProduct.mk ℂ (F.obj (Xᘁ) : Type) (F.obj X : Type) (H.conjugate X v)
  have expand := congrArg l ((B X).sum_repr w)
  simp only [map_sum, map_smul, ← Module.Basis.coord_apply, smul_eq_mul] at expand
  refine expand.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
  change (B X).coord i w * CompactOpening.fibreCap (F := F) (ε_ X (Xᘁ)) (H.conjugate X v) (B X i) = _
  rw [evaluation_dualCoord H B contracts, ← covector_coord, H.covector_conjugate, mul_comm]

omit [Preadditive C] [Linear ℂ C] in
/-- Passing a morphism through a transported evaluation gives its right mate. -/
theorem fibreCap_rightMate {X Y : C} (f : Y ⟶ X) (z : F.obj (Xᘁ)) (v : F.obj Y) :
    CompactOpening.fibreCap (F := F) (ε_ X (Xᘁ)) z (F.map f v) =
      CompactOpening.fibreCap (F := F) (ε_ Y (Yᘁ)) (F.map (fᘁ) z) v := by
  have mate : F.obj (Xᘁ) ◁ F.map f ≫ CompactOpening.transportedCap (I := F) (ε_ X (Xᘁ)) =
      F.map (fᘁ) ▷ F.obj Y ≫ CompactOpening.transportedCap (I := F) (ε_ Y (Yᘁ)) := by
    simp only [CompactOpening.transportedCap, μ_natural_left_assoc, μ_natural_right_assoc,
      ← F.map_comp_assoc, rightAdjointMate_comp_evaluation]
  exact congrArg (fun t : F.obj (Xᘁ) ⊗ F.obj Y ⟶ 𝟙_ (ModuleCat.{0} ℂ) => t (z ⊗ₜ[ℂ] v)) mate

/-- The source adjoint is characterized by the two transported pairings. -/
theorem fibreCap_map_adjoint {X Y : C} (f : X ⟶ Y) (u : F.obj X) (v : F.obj Y) :
    CompactOpening.fibreCap (F := F) (ε_ Y (Yᘁ)) (H.conjugate Y (F.map f u)) v =
      CompactOpening.fibreCap (F := F) (ε_ X (Xᘁ)) (H.conjugate X u) (F.map (dC.adjoint f) v) := by
  rw [H.conjugate_map]
  exact (fibreCap_rightMate (dC.adjoint f) (H.conjugate X u) v).symm

end SymPlGH.NeutralReconstruction.CoordinateAlgebra
