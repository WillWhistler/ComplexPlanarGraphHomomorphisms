module

public import SymPlGH.Literature.CompactOpeningDaggerTensor

/-!
# The algebraic compact opening as a dagger category

The fibre identities and unitary comparisons make the descended
adjoint a monoidal dagger. The original inclusion preserves it.
-/

@[expose] public section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal (ε μ)
open Functor.OplaxMonoidal (η δ)
open scoped TensorProduct

universe uS vS uC vC

variable {S : Type uS} [Category.{vS} S] [MonoidalCategory S] [Preadditive S] [Linear ℂ S]
  [RightRigidCategory S]
variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
variable {dS : MonoidalDagger S} {d : MonoidalDagger C}
variable {I : S ⥤ C} [I.Monoidal] {F : S ⥤ ModuleCat.{0} ℂ}

/-- The conjugate fibre laws and unitary sector functor comparisons. -/
structure DaggerFibre (dS : MonoidalDagger S) (d : MonoidalDagger C) (I : S ⥤ C) [I.Monoidal]
    (F : S ⥤ ModuleCat.{0} ℂ) [F.LaxMonoidal] where
  vectors : ConjugateFibre F dS.toComplexDagger
  preserves : ∀ {A B : S} (f : A ⟶ B), d.adjoint (I.map f) = I.map (dS.adjoint f)
  unitUnitary : d.adjoint (ε I) = η I
  tensorUnitary : ∀ A B, d.adjoint (δ I A B) = μ I A B
  doubleVector : ∀ (A : S) (x : F.obj A),
    vectors.conjugate (Aᘁ) (vectors.conjugate A x) = F.map (adjointDoubleDualIso dS A).hom x
  tensorVector : ∀ (A B : S) (x : F.obj A) (y : F.obj B),
    vectors.conjugate (B ⊗ A) (μ F B A (y ⊗ₜ[ℂ] x)) =
      F.map (rightDualTensorIso B A).inv (μ F (Aᘁ) (Bᘁ) (vectors.conjugate A x ⊗ₜ[ℂ] vectors.conjugate B y))

variable [MonoidalPreadditive C] [MonoidalLinear ℂ C]

namespace DaggerFibre

variable [F.LaxMonoidal] (K : DaggerFibre dS d I F)

/-- The adjoint with involution and reversal of composition on the original coend category. -/
noncomputable def daggerOpened : ComplexDagger (Opened I F) where
  adjoint := openedAdjoint d K.vectors K.preserves
  adjoint_adjoint := openedAdjoint_adjoint d dS K.vectors K.preserves K.tensorUnitary K.unitUnitary K.doubleVector
  adjoint_comp := openedAdjoint_comp d K.vectors K.preserves K.tensorUnitary K.tensorVector
  adjoint_id X := by
    let x : C := X
    let i : Hom I F x x := source (𝟙 x)
    have h := openedAdjoint_comp d K.vectors K.preserves K.tensorUnitary K.tensorVector
      (openedAdjoint d K.vectors K.preserves i) i
    simp only [i, comp_id, openedAdjoint_adjoint d dS K.vectors K.preserves K.tensorUnitary K.unitUnitary
      K.doubleVector] at h
    exact h.symm

/-- The dagger restricts to the given source adjoint. -/
theorem daggerOpened_source {X Y : C} (f : X ⟶ Y) :
    K.daggerOpened.adjoint (source f) = source (d.adjoint f) :=
  openedAdjoint_source d K.vectors K.preserves (fun X => K.daggerOpened.adjoint_id X) f

end DaggerFibre

section Central

variable [BraidedCategory S] {J : S ⥤ Center C} [J.Braided] [F.LaxBraided]
variable (K : DaggerFibre dS d (centralImage J) F)
variable (passageUnitary : ∀ (A : S) (X : C), d.adjoint (centralPassage J A X).hom = (centralPassage J A X).inv)

local notation "IC" => centralImage J

noncomputable local instance : MonoidalCategory (Opened (IC) F) := monoidalOpened J F

/-- The coend dagger preserves both whiskerings and the original coherence maps. -/
noncomputable def daggerMonoidalOpened : MonoidalDagger (Opened (IC) F) where
  toComplexDagger := K.daggerOpened
  adjoint_whiskerLeft := fun X {_ _} f =>
    openedAdjoint_leftWhisker d K.vectors K.preserves passageUnitary (show C from X) f
  adjoint_whiskerRight := fun {_ _} f X =>
    openedAdjoint_rightWhisker d K.vectors K.preserves (show C from X) f
  adjoint_associator X Y Z := by
    let x : C := X
    let y : C := Y
    let z : C := Z
    exact (K.daggerOpened_source (α_ x y z).hom).trans
      (congrArg (source (I := IC) (F := F)) (d.adjoint_associator x y z))
  adjoint_leftUnitor X := by
    let x : C := X
    exact (K.daggerOpened_source (λ_ x).hom).trans
      (congrArg (source (I := IC) (F := F)) (d.adjoint_leftUnitor x))
  adjoint_rightUnitor X := by
    let x : C := X
    exact (K.daggerOpened_source (ρ_ x).hom).trans
      (congrArg (source (I := IC) (F := F)) (d.adjoint_rightUnitor x))

end Central

end SymPlGH.CompactOpening
