module

public import SymPlGH.Literature.CompactOpeningMonoidal
public import SymPlGH.Literature.CompactOpeningSectors
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.LinearAlgebra.DirectSum.Finsupp
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.RingTheory.Finiteness.Bilinear
public import Mathlib.RingTheory.Nilpotent.Defs
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence

/-!
# Comparing compact coend openings

A linear strong monoidal functor of ambient categories carries coend
coefficients along a monoidal identification of the sector images. The
balancing relations belong to the common sector category.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal (ε μ)
open Functor.OplaxMonoidal (η δ)
open scoped DirectSum TensorProduct

universe uS vS uC vC uD vD

variable {S : Type uS} [Category.{vS} S] [MonoidalCategory S]
variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {D : Type uD} [Category.{vD} D] [MonoidalCategory D] [Preadditive D] [Linear ℂ D]
  [MonoidalPreadditive D] [MonoidalLinear ℂ D]
variable {I : S ⥤ C} [I.Monoidal] {I' : S ⥤ D} [I'.Monoidal]
variable (K : C ⥤ D) [K.Monoidal] [K.Additive] [K.Linear ℂ]
variable (τ : I' ≅ I ⋙ K)
variable {F : S ⥤ ModuleCat.{0} ℂ} [F.LaxMonoidal]
variable {W X Y Z : C}

/-- The coefficient of a pure coend arrow after changing ambient categories. -/
def mapCoefficient {A : S} (s : I.obj A ⊗ X ⟶ Y) : I'.obj A ⊗ K.obj X ⟶ K.obj Y :=
  (τ.hom.app A ▷ K.obj X) ≫ μ K (I.obj A) X ≫ K.map s

def mapCoefficientLinear (A : S) :
    (I.obj A ⊗ X ⟶ Y) →ₗ[ℂ] (I'.obj A ⊗ K.obj X ⟶ K.obj Y) :=
  (Linear.leftComp ℂ _ ((τ.hom.app A ▷ K.obj X) ≫ μ K (I.obj A) X)).comp (K.mapLinearMap ℂ)

private theorem mapCoefficientLinear_apply (A : S) (s : I.obj A ⊗ X ⟶ Y) :
    mapCoefficientLinear K τ A s = mapCoefficient K τ s :=
  Category.assoc _ _ _

private theorem mapCoefficient_balance {A B : S} (a : A ⟶ B) (s : I.obj B ⊗ X ⟶ Y) :
    mapCoefficient K τ ((I.map a ▷ X) ≫ s) = (I'.map a ▷ K.obj X) ≫ mapCoefficient K τ s := by
  have pass : τ.hom.app A ≫ K.map (I.map a) = I'.map a ≫ τ.hom.app B := (τ.hom.naturality a).symm
  simp only [mapCoefficient, Functor.map_comp]
  rw [← Functor.LaxMonoidal.μ_natural_left_assoc, ← comp_whiskerRight_assoc, pass, comp_whiskerRight_assoc]

def mapHomFamily (A : S) :
    (I.obj A ⊗ X ⟶ Y) →ₗ[ℂ] (F.obj A) →ₗ[ℂ] Hom I' F (K.obj X) (K.obj Y) :=
  LinearMap.mk₂ ℂ (fun s x => of A (mapCoefficientLinear K τ A s) x)
    (by intros; simp only [map_add, of_add_left])
    (by intros; simp only [map_smul, of_smul_left])
    (fun s => of_add_right A (mapCoefficientLinear K τ A s))
    (fun c s => of_smul_right A c (mapCoefficientLinear K τ A s))

theorem mapHomFamily_balance {A B : S} (a : A ⟶ B) (s : I.obj B ⊗ X ⟶ Y) (x : F.obj A) :
    mapHomFamily K τ A ((I.map a ▷ X) ≫ s) x = mapHomFamily K τ B s (F.map a x) := by
  simp only [mapHomFamily, LinearMap.mk₂_apply, mapCoefficientLinear_apply, mapCoefficient_balance]
  exact of_balance a _ x

/-- Change ambient category on the coend Hom space. -/
def mapHom : Hom I F X Y →ₗ[ℂ] Hom I' F (K.obj X) (K.obj Y) :=
  lift (mapHomFamily (F := F) K τ) (mapHomFamily_balance K τ)

/-- The comparison of compact openings sends a pure arrow to the pure arrow of the mapped
    coefficient. -/
@[simp]
theorem mapHom_of {A : S} (s : I.obj A ⊗ X ⟶ Y) (x : F.obj A) :
    mapHom K τ (of A s x) = of A (mapCoefficient K τ s) x := by
  exact (lift_of _ (mapHomFamily_balance K τ) A s x).trans
    (congrArg (fun t => of A t x) (mapCoefficientLinear_apply K τ A s))

variable [hτ : NatTrans.IsMonoidal τ.hom]

include hτ in
private theorem comparison_unit : τ.hom.app (𝟙_ S) ≫ K.map (η I) = η I' ≫ ε K := by
  apply (cancel_epi (ε I')).mp
  simp only [← Category.assoc, NatTrans.IsMonoidal.unit, Functor.LaxMonoidal.comp_ε,
    Functor.Monoidal.ε_η, Category.id_comp]
  rw [Category.assoc, ← K.map_comp, Functor.Monoidal.ε_η, K.map_id, Category.comp_id]

include hτ in
private theorem comparison_tensor (B A : S) :
    δ I' B A ≫ (τ.hom.app B ⊗ₘ τ.hom.app A) ≫ μ K (I.obj B) (I.obj A) =
      τ.hom.app (B ⊗ A) ≫ K.map (δ I B A) := by
  apply (cancel_mono (K.map (μ I B A))).mp
  simp only [Category.assoc, ← Functor.LaxMonoidal.comp_μ, ← NatTrans.IsMonoidal.tensor,
    Functor.Monoidal.δ_μ_assoc, ← K.map_comp, Functor.Monoidal.δ_μ, K.map_id]
  exact (Category.comp_id _).symm

include hτ in
private theorem mapCoefficient_source (f : X ⟶ Y) :
    mapCoefficient K τ (sourceCoefficient (I := I) f) = sourceCoefficient (I := I') (K.map f) := by
  simp only [mapCoefficient, sourceCoefficient, Functor.map_comp]
  rw [← Functor.LaxMonoidal.μ_natural_left_assoc, ← comp_whiskerRight_assoc, comparison_unit,
    comp_whiskerRight_assoc, ← Functor.LaxMonoidal.left_unitality_assoc]

include hτ in
/-- The comparison of compact openings sends a source arrow to the source arrow of its image. -/
@[simp]
theorem mapHom_source (f : X ⟶ Y) :
    mapHom K τ (source (I := I) (F := F) f) = source (K.map f) := by
  simp only [source, mapHom_of, mapCoefficient_source]

include hτ in
private theorem mapCoefficient_comp {A B : S} (s : I.obj A ⊗ X ⟶ Y) (t : I.obj B ⊗ Y ⟶ Z) :
    mapCoefficient K τ (compositionCoefficient s t) =
      compositionCoefficient (mapCoefficient K τ s) (mapCoefficient K τ t) := by
  have pass :
      ((τ.hom.app B ⊗ₘ τ.hom.app A) ▷ K.obj X) ≫
          (α_ (K.obj (I.obj B)) (K.obj (I.obj A)) (K.obj X)).hom =
        (α_ (I'.obj B) (I'.obj A) (K.obj X)).hom ≫
          I'.obj B ◁ (τ.hom.app A ▷ K.obj X) ≫
            τ.hom.app B ▷ (K.obj (I.obj A) ⊗ K.obj X) := by
    have natural := associator_naturality (τ.hom.app B) (τ.hom.app A) (𝟙 (K.obj X))
    simp only [tensorHom_id, Functor.comp_obj] at natural
    exact natural.trans (congrArg ((α_ (I'.obj B) (I'.obj A) (K.obj X)).hom ≫ ·)
      (tensorHom_def' (show I'.obj B ⟶ K.obj (I.obj B) from τ.hom.app B) (τ.hom.app A ▷ K.obj X)))
  simp only [mapCoefficient, compositionCoefficient, Functor.map_comp, whiskerLeft_comp, Category.assoc]
  rw [← Functor.LaxMonoidal.μ_natural_left_assoc, ← comp_whiskerRight_assoc, ← comparison_tensor K τ B A]
  simp only [comp_whiskerRight, Category.assoc]
  rw [Functor.LaxMonoidal.associativity_assoc, reassoc_of% pass,
    ← Functor.LaxMonoidal.μ_natural_right_assoc]
  rw [← whisker_exchange_assoc (show I'.obj B ⟶ K.obj (I.obj B) from τ.hom.app B) (μ K (I.obj A) X),
    ← whisker_exchange_assoc (show I'.obj B ⟶ K.obj (I.obj B) from τ.hom.app B) (K.map s)]

include hτ in
/-- The opened functor preserves composition. -/
theorem mapHom_comp (f : Hom I F X Y) (g : Hom I F Y Z) :
    mapHom K τ (comp f g) = comp (mapHom K τ f) (mapHom K τ g) := by
  induction f using hom_induction with
  | zero => simp
  | add f f' hf hf' => simp only [map_add, LinearMap.add_apply, hf, hf']
  | pure A s x =>
    induction g using hom_induction with
    | zero => simp
    | add g g' hg hg' => simp only [map_add, hg, hg']
    | pure B t y => simp only [comp_of, compPure, mapHom_of, mapCoefficient_comp]

variable (I I' F) in
include hτ in
/-- The induced linear functor of algebraic openings. -/
def mapOpened : Opened I F ⥤ Opened I' F where
  obj X := K.obj (show C from X)
  map f := mapHom K τ f
  map_id X := by
    change mapHom K τ (source (I := I) (F := F) (𝟙 (show C from X))) = source (𝟙 _)
    rw [mapHom_source, K.map_id]
  map_comp f g := mapHom_comp K τ f g

include hτ in
instance : (mapOpened (I := I) (I' := I') (F := F) K τ).Additive where
  map_add := by
    intro X Y f g
    exact map_add (mapHom K τ) f g

include hτ in
instance : (mapOpened (I := I) (I' := I') (F := F) K τ).Linear ℂ where
  map_smul f z := map_smul (mapHom K τ) z f

section Sectors

variable [Preadditive S] [Linear ℂ S] [I.Additive] [I.Linear ℂ] [I'.Additive] [I'.Linear ℂ]
  [F.Additive] [F.Linear ℂ]
variable {ι : Type*} {γ : ι → S} (d : SectorDecomposition γ)

section Faithful

variable [K.Faithful]

end Faithful

section Full

variable [K.Full]

end Full

end Sectors

end SymPlGH.CompactOpening
