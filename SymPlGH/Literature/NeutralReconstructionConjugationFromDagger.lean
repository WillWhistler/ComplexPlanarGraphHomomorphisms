module

public import SymPlGH.Literature.NeutralReconstructionConjugationCoordinates
public import SymPlGH.Literature.NeutralReconstructionFibreTensor
public import Mathlib.Algebra.Category.FGModuleCat.Basic

/-!
# Fibre conjugation from transported evaluation and the coordinate dagger

The linear dual of a finite fibre is an exact dual. Comparison with the
transported source pairing gives a linear equivalence with that dual.
Composing its inverse with the coordinate Riesz map provides the
conjugation and its normalized evaluations. Adjoint preservation on
morphisms gives the required adjoint-mate naturality.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.NeutralReconstruction.CoordinateAlgebra

open CategoryTheory MonoidalCategory Matrix
open Functor.LaxMonoidal (ε μ)
open Functor.OplaxMonoidal (η δ)
open scoped TensorProduct

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {F : C ⥤ ModuleCat.{0} ℂ} [F.Monoidal]
variable {d : C → ℕ} (B : ∀ X, Module.Basis (Fin (d X)) ℂ (F.obj X))

omit [MonoidalCategory C] [RightRigidCategory C] [F.Monoidal] in
private theorem coordinateRiesz_dotProduct (X : C) (v w : F.obj X) :
    coordinateRiesz B X v w = star ((B X).equivFun v) ⬝ᵥ (B X).equivFun w := by
  have expansion := congrArg (coordinateRiesz B X v) ((B X).sum_repr w)
  simp only [map_sum, map_smul, coordinateRiesz_apply_basis, smul_eq_mul] at expansion
  refine expansion.symm.trans ?_
  simp only [dotProduct, Pi.star_apply, Module.Basis.equivFun_apply, Module.Basis.coord_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

variable (unitaryTensor : ∀ X Y, (tensoratorMatrix F B X Y)ᴴ * tensoratorMatrix F B X Y = 1)

include unitaryTensor in
omit [RightRigidCategory C] in
private theorem coordinateRiesz_tensor (X Y : C) (x x' : F.obj X) (y y' : F.obj Y) :
    coordinateRiesz B (X ⊗ Y) (μ F X Y (x ⊗ₜ[ℂ] y)) (μ F X Y (x' ⊗ₜ[ℂ] y')) =
      coordinateRiesz B X x x' * coordinateRiesz B Y y y' := by
  let b := (B X).tensorProduct (B Y)
  have read (v : (F.obj X : Type) ⊗[ℂ] (F.obj Y : Type)) :
      (B (X ⊗ Y)).equivFun (μ F X Y v) = tensoratorMatrix F B X Y *ᵥ b.equivFun v :=
    (LinearMap.toMatrix_mulVec_repr b (B (X ⊗ Y)) (μ F X Y).hom v).symm
  rw [coordinateRiesz_dotProduct, coordinateRiesz_dotProduct, coordinateRiesz_dotProduct,
    read, read, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, unitaryTensor, Matrix.vecMul_one]
  rw [dotProduct, Fintype.sum_prod_type]
  simp only [dotProduct, b, Pi.star_apply, Module.Basis.equivFun_apply, Module.Basis.tensorProduct_repr_tmul_apply,
    smul_eq_mul, star_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

include unitaryTensor in
/-- An isometric tensorator transports conjugation to the reversed
tensor product of the two conjugated fibres. -/
theorem conjugationFromCoordinates_tensor (X Y : C) (x : F.obj X) (y : F.obj Y) :
    conjugationFromCoordinates B (X ⊗ Y) (μ F X Y (x ⊗ₜ[ℂ] y)) =
      F.map (rightDualTensorIso X Y).inv
        (μ F (Yᘁ) (Xᘁ) (conjugationFromCoordinates B Y y ⊗ₜ[ℂ] conjugationFromCoordinates B X x)) := by
  apply (capDualIso B (X ⊗ Y)).toLinearEquiv.injective
  let b := ((B X).tensorProduct (B Y)).map (Functor.Monoidal.μIso F X Y).toLinearEquiv
  apply b.ext
  rintro ⟨i, j⟩
  rw [capDualIso_apply, capDualIso_apply]
  change _ = CompactOpening.fibreCap (F := F) (ε_ (X ⊗ Y) ((X ⊗ Y)ᘁ)) _
    (μ F X Y (((B X).tensorProduct (B Y)) (i, j)))
  rw [Module.Basis.tensorProduct_apply, cap_conjugation_read, fibreCap_tensor,
    cap_conjugation_read, cap_conjugation_read]
  change coordinateRiesz B (X ⊗ Y) (μ F X Y (x ⊗ₜ[ℂ] y))
    (μ F X Y (((B X).tensorProduct (B Y)) (i, j))) = _
  rw [Module.Basis.tensorProduct_apply]
  exact coordinateRiesz_tensor B unitaryTensor X Y x (B X i) y (B Y j)

variable [Preadditive C] [Linear ℂ C]
variable (dC : ComplexDagger C)
variable (preserves : ∀ {X Y : C} (f : X ⟶ Y),
  physicalMapRead F (B Y) (B X) (dC.adjoint f) = (physicalMapRead F (B X) (B Y) f)ᴴ)

/-- Dagger preservation of the fibre gives the natural conjugation for
adjoint mates. The individual maps are semilinear equivalences. -/
def conjugateFibreOfDagger : CompactOpening.ConjugateFibre F dC where
  conjugate X := (conjugationFromCoordinates B X).toLinearMap
  conjugate_map {X Y} f v := by
    let L := (conjugationFromCoordinates B Y).toLinearMap.comp (F.map f).hom
    let R := (F.map ((dC.adjoint f)ᘁ)).hom.comp (conjugationFromCoordinates B X).toLinearMap
    have natural : L = R := by
      apply (B X).ext
      intro i
      apply (capDualIso B Y).toLinearEquiv.injective
      apply (B Y).ext
      intro j
      rw [capDualIso_apply, capDualIso_apply]
      change CompactOpening.fibreCap (F := F) (ε_ Y (Yᘁ))
          (conjugationFromCoordinates B Y (F.map f (B X i))) (B Y j) =
        CompactOpening.fibreCap (F := F) (ε_ Y (Yᘁ))
          (F.map ((dC.adjoint f)ᘁ) (conjugationFromCoordinates B X (B X i))) (B Y j)
      rw [cap_conjugation_read, coordinateRiesz_apply_basis, ← fibreCap_rightMate,
        cap_conjugation_read, coordinateRiesz_basis_eq_coord]
      have entry := (congrArg (fun M : Matrix (Fin (d X)) (Fin (d Y)) ℂ => M i j) (preserves f)).symm
      simp only [physicalMapRead, Matrix.conjTranspose_apply, LinearMap.toMatrix_apply, ← Module.Basis.coord_apply] at entry
      exact entry
    exact congrArg (fun T : (F.obj X : Type) →ₛₗ[starRingEnd ℂ] (F.obj (Yᘁ) : Type) => T v) natural

/-- The Riesz construction gives the reconstruction datum once the
specified double-dual comparison is supplied. -/
def dualConjugationOfDagger (doubleDual : ∀ X : C, X ≅ (Xᘁ)ᘁ)
    (double : ∀ (X : C) (x : F.obj X),
      conjugationFromCoordinates B (Xᘁ) (conjugationFromCoordinates B X x) = F.map (doubleDual X).hom x) :
    DualConjugation F dC where
  toConjugateFibre := conjugateFibreOfDagger B dC preserves
  bijective X := (conjugationFromCoordinates B X).bijective
  tensor := conjugationFromCoordinates_tensor B unitaryTensor
  doubleDual := doubleDual
  double := double

include preserves in
private theorem coordinateRiesz_adjoint {X Y : C} (f : X ⟶ Y) (x : F.obj X) (y : F.obj Y) :
    coordinateRiesz B Y (F.map f x) y = coordinateRiesz B X x (F.map (dC.adjoint f) y) := by
  rw [← cap_conjugation_read, ← cap_conjugation_read]
  have eq := (conjugateFibreOfDagger B dC preserves).conjugate_map f x
  change conjugationFromCoordinates B Y (F.map f x) = F.map ((dC.adjoint f)ᘁ) (conjugationFromCoordinates B X x) at eq
  rw [eq, ← fibreCap_rightMate]

omit [Preadditive C] [Linear ℂ C] in
private theorem fibreCup_expansion (X : C) :
    F.map (η_ X (Xᘁ)) (ε F (1 : ℂ)) =
      ∑ i, μ F X (Xᘁ) (B X i ⊗ₜ[ℂ] conjugationFromCoordinates B X (B X i)) := by
  let b := (B X).dualBasis.map (capDualIso B X).toLinearEquiv.symm
  have basis (i : Fin (d X)) : b i = conjugationFromCoordinates B X (B X i) := by
    change (capDualIso B X).toLinearEquiv.symm ((B X).dualBasis i) =
      (capDualIso B X).toLinearEquiv.symm (coordinateRiesz B X (B X i))
    rw [coordinateRiesz_basis_eq_coord, Module.Basis.coe_dualBasis]
  let : ExactPairing (F.obj X) (F.obj (Xᘁ)) := CompactOpening.transportedExactPairing (I := F) X (Xᘁ)
  have cap (i j : Fin (d X)) : (ε_ (F.obj X) (F.obj (Xᘁ)) (b i ⊗ₜ[ℂ] B X j) : ℂ) = if i = j then 1 else 0 := by
    change CompactOpening.fibreCap (F := F) (ε_ X (Xᘁ)) (b i) (B X j) = _
    rw [basis, cap_conjugationFromCoordinates]
  have cup := cup_eq_sum_of_evaluation (B X) b cap
  have read := congrArg (μ F X (Xᘁ)).hom cup
  change μ F X (Xᘁ) (δ F X (Xᘁ) (F.map (η_ X (Xᘁ)) (ε F (1 : ℂ)))) = _ at read
  have inverse : δ F X (Xᘁ) ≫ μ F X (Xᘁ) = 𝟙 _ := Functor.Monoidal.δ_μ F X (Xᘁ)
  rw [← ConcreteCategory.comp_apply, inverse, ConcreteCategory.id_apply] at read
  simpa only [map_sum, basis] using read

private theorem cap_adjointDoubleDual (Dg : MonoidalDagger C) (X : C) (x : F.obj X) (z : F.obj (Xᘁ)) :
    CompactOpening.fibreCap (F := F) (ε_ (Xᘁ) ((Xᘁ)ᘁ)) (F.map (CompactOpening.adjointDoubleDualIso Dg X).hom x) z =
      (η F (F.map (Dg.adjoint (η_ X (Xᘁ))) (μ F X (Xᘁ) (x ⊗ₜ[ℂ] z))) : ℂ) := by
  have source : (CompactOpening.adjointDoubleDualIso Dg X).hom ▷ (Xᘁ) ≫ ε_ (Xᘁ) ((Xᘁ)ᘁ) =
      Dg.adjoint (η_ X (Xᘁ)) := by
    refine (@rightAdjointMate_comp_evaluation C _ _ (Xᘁ) (Xᘁ) (RightRigidCategory.rightDual (Xᘁ))
      { rightDual := X, exact := CompactOpening.adjointExactPairing Dg X (Xᘁ) } (𝟙 _)).trans ?_
    change X ◁ 𝟙 (Xᘁ) ≫ Dg.adjoint (η_ X (Xᘁ)) = _
    rw [whiskerLeft_id, Category.id_comp]
  have carried : (F.map (CompactOpening.adjointDoubleDualIso Dg X).hom ▷ F.obj (Xᘁ)) ≫
      CompactOpening.transportedCap (I := F) (ε_ (Xᘁ) ((Xᘁ)ᘁ)) =
      CompactOpening.transportedCap (I := F) (Dg.adjoint (η_ X (Xᘁ))) := by
    rw [← source]
    simp only [CompactOpening.transportedCap, Functor.LaxMonoidal.μ_natural_left_assoc, ← F.map_comp_assoc]
  exact congrArg (fun a : (F.obj X ⊗ F.obj (Xᘁ) : ModuleCat.{0} ℂ) ⟶ 𝟙_ _ => (a (x ⊗ₜ[ℂ] z) : ℂ)) carried

include unitaryTensor in
/-- The double conjugation is the comparison from the adjoint exact
pairing when the fibre also preserves the unit adjoint. -/
theorem conjugationFromCoordinates_double (Dg : MonoidalDagger C)
    (preserve : ∀ {X Y : C} (f : X ⟶ Y),
      physicalMapRead F (B Y) (B X) (Dg.adjoint f) = (physicalMapRead F (B X) (B Y) f)ᴴ)
    (unitRead : ∀ v : F.obj (𝟙_ C), (η F v : ℂ) =
      star ((B (𝟙_ C)).equivFun (ε F (1 : ℂ))) ⬝ᵥ (B (𝟙_ C)).equivFun v)
    (X : C) (x : F.obj X) :
    conjugationFromCoordinates B (Xᘁ) (conjugationFromCoordinates B X x) =
      F.map (CompactOpening.adjointDoubleDualIso Dg X).hom x := by
  apply (capDualIso B (Xᘁ)).toLinearEquiv.injective
  ext z : 1
  rw [capDualIso_apply, capDualIso_apply, cap_conjugation_read, cap_adjointDoubleDual, unitRead,
    ← coordinateRiesz_dotProduct, ← coordinateRiesz_adjoint B Dg.toComplexDagger preserve,
    fibreCup_expansion B X]
  simp only [map_sum, LinearMap.sum_apply, coordinateRiesz_tensor B unitaryTensor,
    coordinateRiesz_basis_eq_coord]
  let read : (F.obj X : Type) →ₗ[ℂ] ℂ :=
    (LinearMap.applyₗ (R := ℂ) z).comp
      ((coordinateRiesz B (Xᘁ)).toLinearMap.comp (conjugationFromCoordinates B X).toLinearMap)
  have expand := congrArg read ((B X).sum_repr x)
  simp only [map_sum, map_smul, smul_eq_mul, read, LinearMap.comp_apply,
    LinearMap.applyₗ_apply_apply, LinearEquiv.coe_toLinearMap] at expand
  exact expand.symm

/-- A dagger-preserving fibre with unitary structural maps gives the
full conjugation datum from its exact evaluation, including the
comparison for the chosen double dual. -/
def dualConjugationOfUnitaryFibre (Dg : MonoidalDagger C)
    (preserve : ∀ {X Y : C} (f : X ⟶ Y),
      physicalMapRead F (B Y) (B X) (Dg.adjoint f) = (physicalMapRead F (B X) (B Y) f)ᴴ)
    (unitRead : ∀ v : F.obj (𝟙_ C), (η F v : ℂ) =
      star ((B (𝟙_ C)).equivFun (ε F (1 : ℂ))) ⬝ᵥ (B (𝟙_ C)).equivFun v) :
    DualConjugation F Dg.toComplexDagger :=
  dualConjugationOfDagger B unitaryTensor Dg.toComplexDagger preserve
    (CompactOpening.adjointDoubleDualIso Dg) (conjugationFromCoordinates_double B unitaryTensor Dg preserve unitRead)

include unitaryTensor in
/-- For the dual conjugation built from a unitary fibre, the fibre cap pairs the conjugate of basis
    vector `i` with basis vector `j` to one if `i = j` and to zero otherwise. -/
theorem cap_dualConjugationOfUnitaryFibre (Dg : MonoidalDagger C)
    (preserve : ∀ {X Y : C} (f : X ⟶ Y),
      physicalMapRead F (B Y) (B X) (Dg.adjoint f) = (physicalMapRead F (B X) (B Y) f)ᴴ)
    (unitRead : ∀ v : F.obj (𝟙_ C), (η F v : ℂ) =
      star ((B (𝟙_ C)).equivFun (ε F (1 : ℂ))) ⬝ᵥ (B (𝟙_ C)).equivFun v)
    (X : C) (i j : Fin (d X)) :
    CompactOpening.fibreCap (F := F) (ε_ X (Xᘁ))
      ((dualConjugationOfUnitaryFibre B unitaryTensor Dg preserve unitRead).conjugate X (B X i)) (B X j) =
      if i = j then 1 else 0 :=
  cap_conjugationFromCoordinates B X i j

end SymPlGH.NeutralReconstruction.CoordinateAlgebra
