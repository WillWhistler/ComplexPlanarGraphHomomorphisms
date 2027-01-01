module

public import SymPlGH.Literature.CompactOpeningContraction
public import Mathlib.LinearAlgebra.BilinearMap

/-!
# The conjugate-dual adjoint on the compact coend

Take the source adjoint, close the sector leg with the transported
evaluation, and conjugate the fibre coordinate into the dual. The
adjoint mate identity gives descent through the balancing relations.
-/

@[expose] public section

namespace SymPlGH

open CategoryTheory MonoidalCategory

universe u v uS vS uC vC

/-- A complex-linear category with a conjugate-linear involutive adjoint. -/
structure ComplexDagger (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] where
  adjoint : ∀ {X Y : C}, (X ⟶ Y) →ₛₗ[starRingEnd ℂ] (Y ⟶ X)
  adjoint_adjoint : ∀ {X Y : C} (f : X ⟶ Y), adjoint (adjoint f) = f
  adjoint_comp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), adjoint (f ≫ g) = adjoint g ≫ adjoint f
  adjoint_id : ∀ X : C, adjoint (𝟙 X) = 𝟙 X

/-- The tensor whiskerings and the coherence isomorphisms preserve the adjoint. -/
structure MonoidalDagger (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [Preadditive C] [Linear ℂ C] extends ComplexDagger C where
  adjoint_whiskerLeft : ∀ (X : C) {Y Z : C} (f : Y ⟶ Z), adjoint (X ◁ f) = X ◁ adjoint f
  adjoint_whiskerRight : ∀ {X Y : C} (f : X ⟶ Y) (Z : C), adjoint (f ▷ Z) = adjoint f ▷ Z
  adjoint_associator : ∀ X Y Z : C, adjoint (α_ X Y Z).hom = (α_ X Y Z).inv
  adjoint_leftUnitor : ∀ X : C, adjoint (λ_ X).hom = (λ_ X).inv
  adjoint_rightUnitor : ∀ X : C, adjoint (ρ_ X).hom = (ρ_ X).inv

namespace CompactOpening

open Functor.LaxMonoidal (μ)
open Functor.OplaxMonoidal (η)
open scoped Classical DirectSum TensorProduct

variable {S : Type uS} [Category.{vS} S] [MonoidalCategory S] [Preadditive S] [Linear ℂ S]
  [RightRigidCategory S]
variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {I : S ⥤ C} [I.LaxMonoidal] {F : S ⥤ ModuleCat.{0} ℂ}
variable {dS : ComplexDagger S} {X Y : C}

/-- Fibre conjugation takes vectors into the fibre of the right dual,
naturally for adjoint mates of sector intertwiners. -/
structure ConjugateFibre (F : S ⥤ ModuleCat.{0} ℂ) (dS : ComplexDagger S) where
  conjugate : ∀ A : S, F.obj A →ₛₗ[starRingEnd ℂ] F.obj (Aᘁ)
  conjugate_map : ∀ {A B : S} (f : A ⟶ B) (x : F.obj A),
    conjugate B (F.map f x) = F.map ((dS.adjoint f)ᘁ) (conjugate A x)

variable (d : MonoidalDagger C) (V : ConjugateFibre F dS)
  (preserves : ∀ {A B : S} (f : A ⟶ B), d.adjoint (I.map f) = I.map (dS.adjoint f))

variable [I.OplaxMonoidal]

/-- The evaluation map transported to the ambient category. -/
def transportedCap {A B : S} (cap : A ⊗ B ⟶ 𝟙_ S) : I.obj A ⊗ I.obj B ⟶ 𝟙_ C :=
  μ I A B ≫ I.map cap ≫ η I

/-- Close the adjointed coefficient by the transported sector evaluation. -/
def capCoefficient {A B : S} (cap : A ⊗ B ⟶ 𝟙_ S) (g : Y ⟶ I.obj B ⊗ X) :
    I.obj A ⊗ Y ⟶ X :=
  I.obj A ◁ g ≫ (α_ (I.obj A) (I.obj B) X).inv ≫ transportedCap cap ▷ X ≫ (λ_ X).hom

def capCoefficientLinear {A B : S} (cap : A ⊗ B ⟶ 𝟙_ S) :
    (Y ⟶ I.obj B ⊗ X) →ₗ[ℂ] (I.obj A ⊗ Y ⟶ X) where
  toFun := capCoefficient cap
  map_add' f g := by simp only [capCoefficient, MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp]
  map_smul' r f := by simp only [capCoefficient, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, RingHom.id_apply]

omit [Preadditive S] [Linear ℂ S] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
private theorem transportedCap_mate {A B : S} (b : B ⟶ A) :
    I.obj (Aᘁ) ◁ I.map b ≫ transportedCap (ε_ A (Aᘁ)) =
      I.map (bᘁ) ▷ I.obj B ≫ transportedCap (ε_ B (Bᘁ)) := by
  simp only [transportedCap, Functor.LaxMonoidal.μ_natural_left_assoc,
    Functor.LaxMonoidal.μ_natural_right_assoc, ← I.map_comp_assoc, rightAdjointMate_comp_evaluation]

omit [Preadditive S] [Linear ℂ S] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
private theorem capCoefficient_mate {A B : S} (b : B ⟶ A) (g : Y ⟶ I.obj B ⊗ X) :
    capCoefficient (ε_ A (Aᘁ)) (g ≫ (I.map b ▷ X)) =
      (I.map (bᘁ) ▷ Y) ≫ capCoefficient (ε_ B (Bᘁ)) g := by
  simp only [capCoefficient, whiskerLeft_comp, Category.assoc]
  calc
    _ = 𝟙 _ ⊗≫ I.obj (Aᘁ) ◁ g ⊗≫
        ((I.obj (Aᘁ) ◁ I.map b) ≫ transportedCap (ε_ A (Aᘁ))) ▷ X ⊗≫ 𝟙 _ := by
      simp only [monoidalComp, comp_whiskerRight]
      monoidal
    _ = 𝟙 _ ⊗≫ (I.obj (Aᘁ) ◁ g ≫ I.map (bᘁ) ▷ (I.obj B ⊗ X)) ⊗≫
        transportedCap (I := I) (ε_ B (Bᘁ)) ▷ X ⊗≫ 𝟙 _ := by
      rw [transportedCap_mate]
      simp only [monoidalComp, comp_whiskerRight]
      monoidal
    _ = _ := by
      rw [whisker_exchange]
      simp only [monoidalComp]
      monoidal

noncomputable def adjointFamily (A : S) :
    (I.obj A ⊗ X ⟶ Y) →ₛₗ[starRingEnd ℂ] F.obj A →ₛₗ[starRingEnd ℂ] Hom I F Y X :=
  let e := (capCoefficientLinear (I := I) (X := X) (Y := Y) (ε_ A (Aᘁ))).comp d.adjoint
  let v := V.conjugate A
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (starRingEnd ℂ) (fun s x => of (Aᘁ) (e s) (v x))
    (fun s t x => by rw [map_add, of_add_left])
    (fun c s x => by rw [map_smulₛₗ, of_smul_left])
    (fun s x y => by rw [map_add, of_add_right])
    (fun c s x => by rw [map_smulₛₗ, of_smul_right])

include preserves in
theorem adjointFamily_balance {A B : S} (a : A ⟶ B) (s : I.obj B ⊗ X ⟶ Y) (x : F.obj A) :
    adjointFamily d V A ((I.map a ▷ X) ≫ s) x = adjointFamily d V B s (F.map a x) := by
  change of (Aᘁ) (capCoefficient (ε_ A (Aᘁ)) (d.adjoint (((I.map a) ▷ X) ≫ s))) (V.conjugate A x) =
    of (Bᘁ) (capCoefficient (ε_ B (Bᘁ)) (d.adjoint s)) (V.conjugate B (F.map a x))
  rw [d.adjoint_comp, d.adjoint_whiskerRight, preserves, capCoefficient_mate, of_balance, V.conjugate_map]

noncomputable def adjointTerms : Terms I F X Y →ₛₗ[starRingEnd ℂ] Hom I F Y X :=
  let assemble : Terms I F X Y →+ Hom I F Y X :=
    DirectSum.toAddMonoid fun A => (TensorProduct.lift (adjointFamily d V A)).toAddMonoidHom
  { assemble with
    map_smul' := by
      intro c t
      change assemble (c • t) = (starRingEnd ℂ) c • assemble t
      induction t using DirectSum.induction_on with
      | zero => simp
      | add a b ha hb => simp only [smul_add, map_add, ha, hb]
      | of A a =>
        rw [← DirectSum.of_smul]
        dsimp only [assemble]
        rw [DirectSum.toAddMonoid_of, DirectSum.toAddMonoid_of]
        exact map_smulₛₗ (TensorProduct.lift (adjointFamily d V A)) c a }

theorem adjointTerms_term (A : S) (s : I.obj A ⊗ X ⟶ Y) (x : F.obj A) :
    adjointTerms d V (term I F X Y A s x) = adjointFamily d V A s x := by
  change DirectSum.toAddMonoid (fun B => (TensorProduct.lift (adjointFamily d V B)).toAddMonoidHom)
    (DirectSum.of _ A (s ⊗ₜ[ℂ] x)) = _
  rw [DirectSum.toAddMonoid_of]
  rfl

/-- Conjugate-linear descent of the bent adjoint through the coend. -/
noncomputable def openedAdjoint : Hom I F X Y →ₛₗ[starRingEnd ℂ] Hom I F Y X :=
  (relations I F X Y).liftQ (adjointTerms d V) (by
    apply Submodule.span_le.mpr
    rintro _ ⟨A, B, a, s, x, rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [map_sub, adjointTerms_term, adjointTerms_term,
      adjointFamily_balance d V preserves, sub_self])

/-- The adjoint on a pure coend arrow uses the actual right dual and its evaluation. -/
theorem openedAdjoint_of (A : S) (s : I.obj A ⊗ X ⟶ Y) (x : F.obj A) :
    openedAdjoint d V preserves (of A s x) =
      of (Aᘁ) (capCoefficient (ε_ A (Aᘁ)) (d.adjoint s)) (V.conjugate A x) := by
  change adjointTerms d V (term I F X Y A s x) = _
  rw [adjointTerms_term]
  rfl

end CompactOpening

end SymPlGH
