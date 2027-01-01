module

public import SymPlGH.Literature.CompactOpeningDaggerDuality
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.RingTheory.Finiteness.Bilinear
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence

/-!
# Fibre conjugation from transported evaluation and coordinates

The linear dual of a finite fibre is an exact dual. Comparison with the
transported source pairing gives a linear equivalence with that dual.
Composing its inverse with the coordinate Riesz map provides the
conjugation, whose transported cap reads the Kronecker delta in the
original and conjugated coordinate bases.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.NeutralReconstruction.CoordinateAlgebra

open CategoryTheory MonoidalCategory Matrix
open Functor.LaxMonoidal (ε μ)
open Functor.OplaxMonoidal (η δ)
open scoped TensorProduct

/-- The evaluation pairing of a finite-dimensional space with its dual. -/
@[instance_reducible]
def standardPairing (V : ModuleCat.{0} ℂ) [Module.Finite ℂ V] :
    ExactPairing V (ModuleCat.of ℂ (Module.Dual ℂ V)) :=
  let W : FGModuleCat.{0} ℂ := ⟨V, inferInstanceAs (Module.Finite ℂ V)⟩
  CompactOpening.transportedExactPairing (I := (ModuleCat.isFG ℂ).ι) W (FGModuleCat.FGModuleCatDual ℂ W)

/-- The evaluation of the standard pairing sends `l ⊗ v` to `l v`. -/
theorem standardPairing_evaluation (V : ModuleCat.{0} ℂ) [Module.Finite ℂ V]
    (l : Module.Dual ℂ V) (v : V) :
    ((standardPairing V).evaluation : (ModuleCat.of ℂ (Module.Dual ℂ V) ⊗ V : ModuleCat.{0} ℂ) ⟶ 𝟙_ _)
      (l ⊗ₜ[ℂ] v) = l v := by
  change (CompactOpening.transportedCap (I := (ModuleCat.isFG ℂ).ι)
    (FGModuleCat.FGModuleCatEvaluation ℂ (⟨V, inferInstanceAs (Module.Finite ℂ V)⟩ : FGModuleCat.{0} ℂ)))
      (l ⊗ₜ[ℂ] v) = _
  simp only [CompactOpening.transportedCap, ObjectProperty.ι_μ, Category.id_comp, ObjectProperty.ι_map]
  rfl

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {F : C ⥤ ModuleCat.{0} ℂ} [F.Monoidal]
variable {d : C → ℕ} (B : ∀ X, Module.Basis (Fin (d X)) ℂ (F.obj X))

/-- The transported right dual is the linear dual, via the evaluation. -/
def capDualIso (X : C) : F.obj (Xᘁ) ≅ ModuleCat.of ℂ (Module.Dual ℂ (F.obj X)) := by
  let : Module.Finite ℂ (F.obj X) := Module.Finite.of_basis (B X)
  exact rightDualIso (CompactOpening.transportedExactPairing (I := F) X (Xᘁ)) (standardPairing (F.obj X))

/-- The dual isomorphism given by the cap pairs `z` with `v` by the fibre cap of the evaluation. -/
theorem capDualIso_apply (X : C) (z : F.obj (Xᘁ)) (v : F.obj X) :
    (capDualIso B X).toLinearEquiv z v = CompactOpening.fibreCap (F := F) (ε_ X (Xᘁ)) z v := by
  let : Module.Finite ℂ (F.obj X) := Module.Finite.of_basis (B X)
  let p := CompactOpening.transportedExactPairing (I := F) X (Xᘁ)
  let q := standardPairing (F.obj X)
  have mate : ((capDualIso B X).hom ▷ F.obj X) ≫ q.evaluation = p.evaluation := by
    let hq : @HasRightDual (ModuleCat.{0} ℂ) _ _ (F.obj X) :=
      { rightDual := ModuleCat.of ℂ (Module.Dual ℂ (F.obj X)), exact := q }
    let hp : @HasRightDual (ModuleCat.{0} ℂ) _ _ (F.obj X) :=
      { rightDual := F.obj (Xᘁ), exact := p }
    have h := @rightAdjointMate_comp_evaluation (ModuleCat.{0} ℂ) _ _ (F.obj X) (F.obj X)
      hq hp (𝟙 (F.obj X))
    rw [whiskerLeft_id, Category.id_comp] at h
    exact h
  have value := congrArg (fun a : (F.obj (Xᘁ) ⊗ F.obj X : ModuleCat.{0} ℂ) ⟶ 𝟙_ (ModuleCat.{0} ℂ) =>
    a (z ⊗ₜ[ℂ] v)) mate
  change ((standardPairing (F.obj X)).evaluation :
    (ModuleCat.of ℂ (Module.Dual ℂ (F.obj X)) ⊗ F.obj X : ModuleCat.{0} ℂ) ⟶ 𝟙_ _)
      (((capDualIso B X).toLinearEquiv z) ⊗ₜ[ℂ] v) = _ at value
  rw [standardPairing_evaluation] at value
  exact value

/-- The conjugate-linear Riesz identification of a fibre with its dual given by the coordinates of
    the basis. -/
def coordinateRiesz (X : C) : (F.obj X : Type) ≃ₛₗ[starRingEnd ℂ] Module.Dual ℂ (F.obj X) :=
  ((B X).equivFun.trans (starLinearEquiv ℂ (A := Fin (d X) → ℂ))).trans (B X).dualBasis.equivFun.symm

omit [MonoidalCategory C] [RightRigidCategory C] [F.Monoidal] in
/-- The coordinate Riesz functional of `v` takes the basis vector `i` to the conjugate of the
    `i`-th coordinate of `v`. -/
theorem coordinateRiesz_apply_basis (X : C) (v : F.obj X) (i : Fin (d X)) :
    coordinateRiesz B X v (B X i) = star ((B X).coord i v) := by
  rw [← Module.Basis.dualBasis_equivFun]
  change (B X).dualBasis.equivFun ((B X).dualBasis.equivFun.symm (star ((B X).equivFun v))) i = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

omit [MonoidalCategory C] [RightRigidCategory C] [F.Monoidal] in
/-- The coordinate Riesz map sends a basis vector to its coordinate functional. -/
theorem coordinateRiesz_basis_eq_coord (X : C) (i : Fin (d X)) :
    coordinateRiesz B X (B X i) = (B X).coord i := by
  apply (B X).ext
  intro j
  simp only [coordinateRiesz_apply_basis, Module.Basis.coord_apply, Module.Basis.repr_self_apply]
  by_cases h : i = j <;> simp [h, eq_comm]

/-- The unique conjugation pairing a fibre vector by its coordinate
Riesz functional against the literal transported evaluation. -/
def conjugationFromCoordinates (X : C) : (F.obj X : Type) ≃ₛₗ[starRingEnd ℂ] (F.obj (Xᘁ) : Type) :=
  (coordinateRiesz B X).trans (capDualIso B X).toLinearEquiv.symm

/-- The fibre cap applied to the conjugate of `v` and to `w` is the coordinate Riesz pairing of `v`
    and `w`. -/
theorem cap_conjugation_read (X : C) (v w : F.obj X) :
    CompactOpening.fibreCap (F := F) (ε_ X (Xᘁ)) (conjugationFromCoordinates B X v) w =
      coordinateRiesz B X v w := by
  rw [← capDualIso_apply B X]
  change (capDualIso B X).toLinearEquiv ((capDualIso B X).toLinearEquiv.symm (coordinateRiesz B X v)) w = _
  rw [LinearEquiv.apply_symm_apply]

/-- The actual right cap reads the Kronecker delta in the original and
conjugated coordinate bases. -/
theorem cap_conjugationFromCoordinates (X : C) (i j : Fin (d X)) :
    CompactOpening.fibreCap (F := F) (ε_ X (Xᘁ)) (conjugationFromCoordinates B X (B X i)) (B X j) =
      if i = j then 1 else 0 := by
  rw [cap_conjugation_read, coordinateRiesz_basis_eq_coord, Module.Basis.coord_apply, Module.Basis.repr_self_apply]
  by_cases h : i = j
  · simp [h]
  · simp [h, show j ≠ i from fun eq => h eq.symm]

private abbrev snakeUnit : ModuleCat.{0} ℂ := 𝟙_ _

local notation "U" => snakeUnit

section Snake

variable {V W : ModuleCat.{0} ℂ} [ExactPairing V W]

/-- The map `V ⊗ W ⟶ V` bending the second factor with the evaluation against `x`. -/
def bendAt (x : V) : (V ⊗ W : ModuleCat.{0} ℂ) →ₗ[ℂ] (V : Type) :=
  (ρ_ V).hom.hom ∘ₗ (V ◁ ε_ V W).hom ∘ₗ (α_ V W V).hom.hom ∘ₗ
    (TensorProduct.mk ℂ (V ⊗ W : ModuleCat.{0} ℂ) V).flip x

/-- Bending at `x` evaluates the pairing. -/
theorem bendAt_tmul (v : V) (w : W) (x : V) :
    bendAt (W := W) x (v ⊗ₜ[ℂ] w) = (ε_ V W (w ⊗ₜ[ℂ] x)) • v := rfl

/-- Bending the cup at `x` returns `x`. -/
theorem bendAt_cup (x : V) : bendAt (W := W) x (η_ V W (1 : ℂ)) = x := by
  have snake := congrArg (fun f : U ⊗ V ⟶ V ⊗ U => (f ≫ (ρ_ V).hom) ((1 : ℂ) ⊗ₜ[ℂ] x))
    (ExactPairing.evaluation_coevaluation V W)
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, ModuleCat.hom_comp,
    LinearMap.comp_apply, ModuleCat.MonoidalCategory.whiskerRight_apply,
    ModuleCat.MonoidalCategory.leftUnitor_hom_apply, one_smul] at snake
  exact snake

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- An evaluation pairing with the Kronecker delta has the standard cup
in the two bases. -/
theorem cup_eq_sum_of_evaluation (b : Module.Basis m ℂ V) (c : Module.Basis m ℂ W)
    (evaluate : ∀ i j, (ε_ V W (c i ⊗ₜ[ℂ] b j) : ℂ) = if i = j then 1 else 0) :
    η_ V W (1 : ℂ) = ∑ i, b i ⊗ₜ[ℂ] c i := by
  let p := b.tensorProduct c
  have read (i j : m) : (b.coord i).comp (bendAt (W := W) (b j)) = p.coord (i, j) := by
    apply p.ext
    rintro ⟨r, s⟩
    change ((b.coord i).comp (bendAt (W := W) (b j))) ((b.tensorProduct c) (r, s)) =
      p.coord (i, j) ((b.tensorProduct c) (r, s))
    rw [Module.Basis.tensorProduct_apply, LinearMap.comp_apply, bendAt_tmul, evaluate, map_smul]
    simp only [p, Module.Basis.coord_apply, Module.Basis.tensorProduct_repr_tmul_apply, Module.Basis.repr_self_apply]
  have bend_sum (j : m) : bendAt (W := W) (b j) (∑ i, b i ⊗ₜ[ℂ] c i) = b j := by
    simp only [map_sum, bendAt_tmul, evaluate]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ ne
      simp [ne]
    · simp
  apply p.equivFun.injective
  funext q
  rcases q with ⟨i, j⟩
  change p.coord (i, j) (η_ V W (1 : ℂ)) = p.coord (i, j) (∑ k, b k ⊗ₜ[ℂ] c k)
  rw [← read, LinearMap.comp_apply, LinearMap.comp_apply, bendAt_cup, bend_sum]

end Snake

end SymPlGH.NeutralReconstruction.CoordinateAlgebra
