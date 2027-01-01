module

public import SymPlGH.Literature.CompactOpeningDagger
public import SymPlGH.Literature.NeutralReconstructionCoordinateAlgebra

/-!
# Conjugation of the scalar coend

Conjugation takes a vector to the fibre of the right dual and sends a
covector to the conjugate covector there. The adjoint-mate equation
respects balancing. The tensor and double-dual equations make the
descended map a star operation on the scalar coefficient algebra.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.NeutralReconstruction.CoordinateAlgebra

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal (μ)
open Functor.OplaxMonoidal (δ)
open Functor.Monoidal (δ_μ)
open scoped Classical TensorProduct

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [Linear ℂ C]
variable {F : C ⥤ ModuleCat.{0} ℂ} [F.Monoidal] {dC : ComplexDagger C}

/-- The conjugations of a finite-dimensional unitary fibre, with the
tensor and double-dual comparison maps. -/
structure DualConjugation (F : C ⥤ ModuleCat.{0} ℂ) [F.Monoidal] (dC : ComplexDagger C)
    extends CompactOpening.ConjugateFibre F dC where
  bijective : ∀ X, Function.Bijective (conjugate X)
  tensor : ∀ (X Y : C) (x : F.obj X) (y : F.obj Y),
    conjugate (X ⊗ Y) (μ F X Y (x ⊗ₜ[ℂ] y)) =
      F.map (rightDualTensorIso X Y).inv (μ F (Yᘁ) (Xᘁ) (conjugate Y y ⊗ₜ[ℂ] conjugate X x))
  doubleDual : ∀ X : C, X ≅ (Xᘁ)ᘁ
  double : ∀ (X : C) (x : F.obj X), conjugate (Xᘁ) (conjugate X x) = F.map (doubleDual X).hom x

namespace DualConjugation

variable (H : DualConjugation F dC)

/-- The conjugate-linear equivalence with the fibre of the right dual. -/
def vectorEquiv (X : C) : (F.obj X : Type) ≃ₛₗ[starRingEnd ℂ] (F.obj (Xᘁ) : Type) :=
  LinearEquiv.ofBijective (H.conjugate X) (H.bijective X)

/-- The conjugate covector evaluates by complex conjugation on the
conjugate vector. -/
def covector (X : C) : ((F.obj X : Type) →ₗ[ℂ] ℂ) ≃ₛₗ[starRingEnd ℂ] ((F.obj (Xᘁ) : Type) →ₗ[ℂ] ℂ) :=
  (H.vectorEquiv X).arrowCongr (starLinearEquiv ℂ (A := ℂ))

/-- The covector of `l` at the conjugate of `x` is the complex conjugate of `l x`. -/
@[simp]
theorem covector_conjugate (X : C) (l : (F.obj X : Type) →ₗ[ℂ] ℂ) (x : F.obj X) :
    H.covector X l (H.conjugate X x) = star (l x) := by
  change star (l ((H.vectorEquiv X).symm (H.vectorEquiv X x))) = _
  rw [LinearEquiv.symm_apply_apply]

private theorem covector_natural {X Y : C} (f : X ⟶ Y) (l : (F.obj Y : Type) →ₗ[ℂ] ℂ) :
    (H.covector Y l).comp (F.map ((dC.adjoint f)ᘁ)).hom = H.covector X (l.comp (F.map f).hom) := by
  ext v : 1
  obtain ⟨x, rfl⟩ := (H.bijective X).2 v
  change H.covector Y l (F.map ((dC.adjoint f)ᘁ) (H.conjugate X x)) = _
  rw [← H.conjugate_map f x, covector_conjugate, covector_conjugate]
  rfl

def starFamily (X : C) : (F.obj X ⊗ 𝟙_ (ModuleCat.{0} ℂ) ⟶ 𝟙_ (ModuleCat.{0} ℂ))
    →ₛₗ[starRingEnd ℂ] (F.obj X : Type) →ₛₗ[starRingEnd ℂ] Algebra F :=
  let u := (H.covector X).toLinearMap.comp (coefficientHomEquiv F X).symm.toLinearMap
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (starRingEnd ℂ)
    (fun s x => coefficient F (Xᘁ) (u s) (H.conjugate X x))
    (fun s t x => by simp only [map_add, LinearMap.add_apply])
    (fun r s x => by simp only [map_smulₛₗ, LinearMap.smul_apply, RingHom.id_apply])
    (fun s x y => by simp only [map_add])
    (fun r s x => by simp only [map_smulₛₗ, RingHom.id_apply])

private theorem starFamily_of_covector (X : C) (l : (F.obj X : Type) →ₗ[ℂ] ℂ) (x : F.obj X) :
    H.starFamily X (coefficientHom F l) x = coefficient F (Xᘁ) (H.covector X l) (H.conjugate X x) := by
  change coefficient F (Xᘁ) (H.covector X ((coefficientHomEquiv F X).symm (coefficientHom F l)))
    (H.conjugate X x) = _
  rw [← coefficientHomEquiv_apply, LinearEquiv.symm_apply_apply]

theorem starFamily_balance {X Y : C} (f : X ⟶ Y)
    (s : F.obj Y ⊗ 𝟙_ (ModuleCat.{0} ℂ) ⟶ 𝟙_ (ModuleCat.{0} ℂ)) (x : F.obj X) :
    H.starFamily X ((F.map f ▷ 𝟙_ (ModuleCat.{0} ℂ)) ≫ s) x = H.starFamily Y s (F.map f x) := by
  obtain ⟨l, rfl⟩ := coefficientHom_surjective F Y s
  rw [coefficientHom_comp, starFamily_of_covector, starFamily_of_covector, H.conjugate_map,
    coefficient_natural, covector_natural]

/-- The monoidal unit of complex modules. -/
abbrev scalarUnit : ModuleCat.{0} ℂ := 𝟙_ _

local notation "U" => scalarUnit

def starTerms : CompactOpening.Terms F F U U →ₛₗ[starRingEnd ℂ] Algebra F :=
  let assemble : CompactOpening.Terms F F U U →+ Algebra F :=
    DirectSum.toAddMonoid fun X => (TensorProduct.lift (H.starFamily X)).toAddMonoidHom
  { assemble with
    map_smul' := by
      intro r t
      change assemble (r • t) = (starRingEnd ℂ) r • assemble t
      induction t using DirectSum.induction_on with
      | zero => simp
      | add a b ha hb => simp only [smul_add, map_add, ha, hb]
      | of X a =>
        rw [← DirectSum.of_smul]
        dsimp only [assemble]
        rw [DirectSum.toAddMonoid_of, DirectSum.toAddMonoid_of]
        exact map_smulₛₗ (TensorProduct.lift (H.starFamily X)) r a }

theorem starTerms_term (X : C) (s : F.obj X ⊗ U ⟶ U) (x : F.obj X) :
    H.starTerms (CompactOpening.term F F U U X s x) = H.starFamily X s x := by
  change DirectSum.toAddMonoid (fun Y => (TensorProduct.lift (H.starFamily Y)).toAddMonoidHom)
    (DirectSum.of _ X (s ⊗ₜ[ℂ] x)) = _
  rw [DirectSum.toAddMonoid_of]
  rfl

/-- The conjugate-linear coefficient operation after descending through
all the coend balancing relations. -/
def starMap : Algebra F →ₛₗ[starRingEnd ℂ] Algebra F :=
  (CompactOpening.relations F F U U).liftQ H.starTerms (by
    apply Submodule.span_le.mpr
    rintro _ ⟨X, Y, f, s, x, rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [map_sub, starTerms_term, starTerms_term, starFamily_balance, sub_self]) ∘ₛₗ End.linearEquiv.toLinearMap

/-- The star of a coefficient is the conjugate coefficient. -/
@[simp]
theorem starMap_coefficient (X : C) (l : (F.obj X : Type) →ₗ[ℂ] ℂ) (x : F.obj X) :
    H.starMap (coefficient F X l x) = coefficient F (Xᘁ) (H.covector X l) (H.conjugate X x) := by
  change H.starTerms (CompactOpening.term F F U U X (coefficientHom F l) x) = _
  rw [starTerms_term, starFamily_of_covector]

private theorem covector_tensor {X Y : C} (l : (F.obj X : Type) →ₗ[ℂ] ℂ) (m : (F.obj Y : Type) →ₗ[ℂ] ℂ) :
    (H.covector (X ⊗ Y) (tensorCovector F l m)).comp (F.map (rightDualTensorIso X Y).inv).hom =
      tensorCovector F (H.covector Y m) (H.covector X l) := by
  ext v : 1
  have forth : μ F (Yᘁ) (Xᘁ) (δ F (Yᘁ) (Xᘁ) v) = v :=
    congrArg (fun a : F.obj ((Yᘁ) ⊗ (Xᘁ)) ⟶ F.obj ((Yᘁ) ⊗ (Xᘁ)) => a v) (δ_μ F (Yᘁ) (Xᘁ))
  rw [← forth]
  generalize δ F (Yᘁ) (Xᘁ) v = w
  induction w using TensorProduct.inductionOn with
  | add w₁ w₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | tmul y x =>
    obtain ⟨y, rfl⟩ := (H.bijective Y).2 y
    obtain ⟨x, rfl⟩ := (H.bijective X).2 x
    change H.covector (X ⊗ Y) (tensorCovector F l m)
      (F.map (rightDualTensorIso X Y).inv (μ F (Yᘁ) (Xᘁ) (H.conjugate Y y ⊗ₜ[ℂ] H.conjugate X x))) = _
    rw [← H.tensor, covector_conjugate, tensorCovector_tensor, tensorCovector_tensor,
      covector_conjugate, covector_conjugate, star_mul]

/-- The star map on the scalar coend reverses products. -/
theorem starMap_mul (a b : Algebra F) : H.starMap (a * b) = H.starMap b * H.starMap a := by
  induction a using coefficient_induction F with
  | zero => rw [zero_mul, map_zero, mul_zero]
  | add a a' ha ha' => simp only [add_mul, map_add, ha, ha', mul_add]
  | pure X l x =>
    induction b using coefficient_induction F with
    | zero => rw [mul_zero, map_zero, zero_mul]
    | add b b' hb hb' => simp only [mul_add, map_add, hb, hb', add_mul]
    | pure Y m y =>
      rw [coefficient_mul, starMap_coefficient, H.tensor, coefficient_natural, covector_tensor,
        starMap_coefficient, starMap_coefficient, coefficient_mul]

/-- The star map is an involution. -/
theorem starMap_involutive : Function.Involutive H.starMap := by
  intro a
  induction a using coefficient_induction F with
  | zero => rw [map_zero, map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | pure X l x =>
    rw [starMap_coefficient, starMap_coefficient, H.double, coefficient_natural]
    apply congrArg (fun l => coefficient F X l x)
    ext v : 1
    change H.covector (Xᘁ) (H.covector X l) (F.map (H.doubleDual X).hom v) = _
    rw [← H.double, covector_conjugate, covector_conjugate, star_star]

/-- The scalar coend star ring coming from the fibre conjugations. -/
@[instance_reducible]
def starRing : StarRing (Algebra F) where
  star := H.starMap
  star_involutive := H.starMap_involutive
  star_mul := H.starMap_mul
  star_add := map_add H.starMap

end DualConjugation

end SymPlGH.NeutralReconstruction.CoordinateAlgebra
