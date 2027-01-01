module

public import SymPlGH.Literature.CompactOpeningEvenCenter
public import SymPlGH.Literature.CompactOpeningFullSubcategoryCenter
public import SymPlGH.Literature.CompactOpeningUnitaryFibreCompletion
public import SymPlGH.Literature.CompactOpeningEvenStructuralRows
public import SymPlGH.Literature.CompactOpeningFiniteDaggerProjections
public import SymPlGH.Literature.CompactOpeningEvenUnit
public import SymPlGH.Literature.CompactOpeningUnitaryFibreInputs
public import SymPlGH.Literature.NeutralReconstructionGroup

/-!
# Positive rows of the actual even structural coend

The central structural image is the literal full inclusion. The
orthogonal sectors used in the even fibre reconstruction give the
same normalized sector expectation on the structural opening.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CompactOpening.GradeProjectors

open CategoryTheory Limits MonoidalCategory Matrix Idempotents ComplexDagger
open Functor.LaxMonoidal (ε)
open Functor.OplaxMonoidal (η)
open NeutralReconstruction

universe u v w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [LeftRigidCategory C] [IsIdempotentComplete C]
  {Γ : Type w} [CommGroup Γ] [Fintype Γ] (G : GradeProjectors C Γ) (T : G.toStructuralGrading.Balanced)
  (D : MonoidalDagger C)

local notation "E" => GradeProjectors.Even G T
local notation "J" => GradeProjectors.evenCenter G T
local notation "I" => centralImage (J)
local notation "P" => GradeProjectors.evenProperty G T
local notation "DE" => GradeProjectors.evenDagger G T D

variable (F : G.Even T ⥤ ModuleCat.{0} ℂ) [F.Braided] [F.Additive] [F.Linear ℂ] [F.Faithful]
  {n : G.Even T → ℕ} (B : ∀ X, Module.Basis (Fin (n X)) ℂ (F.obj X))
  (adjoint : ∀ {X Y : G.Even T} (f : X ⟶ Y),
    physicalMapRead F (B Y) (B X) ((G.evenDagger T D).adjoint f) = (physicalMapRead F (B X) (B Y) f)ᴴ)
  (tensor : ∀ X Y, (tensoratorMatrix F B X Y)ᴴ * tensoratorMatrix F B X Y = 1)
  (unitFibre : ∀ v : F.obj (𝟙_ (G.Even T)), (η F v : ℂ) =
    star ((B (𝟙_ (G.Even T))).equivFun (ε F (1 : ℂ))) ⬝ᵥ (B (𝟙_ (G.Even T))).equivFun v)

/-- The chosen unitary fibre equips the actual structural coend with its descended dagger. -/
def evenDaggerFibre : DaggerFibre (DE) D (I) F :=
  daggerFibreOfUnitaryCoordinates (DE) D (I) F B adjoint tensor unitFibre
    (fullSubcategoryCenter_preservesAdjoint (P) D)
    (fullSubcategoryCenter_unitUnitary (P) D)
    (fullSubcategoryCenter_tensorUnitary (P) D)

variable (sourceRows : ∀ X : C, D.toComplexDagger.RowState X) (finite : SymPlGH.HasFinDimHom (G.Even T))
  (unit : ScalarSimple (𝟙_ C))

local notation "sectors" => OrthogonalSectorDecomposition.toSectorDecomposition
  (GradeProjectors.evenOrthogonalSectorsOfEvenRows G T D
    (fun X => GradeProjectors.evenRowState G T D (sourceRows (ObjectProperty.FullSubcategory.obj X))) finite)
local notation "simpleUnit" => GradeProjectors.evenUnit_scalarSimple G T unit
local notation "unitSector" => Iso.symm (SimpleSector.ofScalarSimpleIso (𝟙_ E) (simpleUnit))

/-- The positive normalized expectation on every structural row. -/
def evenOpenedRowStateOfUnitaryCoordinates (X : Opened (I) F) :
    (evenDaggerFibre G T D F B adjoint tensor unitFibre).daggerOpened.RowState X :=
  expectRowStateOfUnitaryCoordinates (DE) D (I) F B adjoint tensor unitFibre
    (fullSubcategoryCenter_preservesAdjoint (P) D)
    (fullSubcategoryCenter_unitUnitary (P) D)
    (fullSubcategoryCenter_tensorUnitary (P) D)
    (sectors) (unitSector)
    (fun k : SimpleSector E => fibreDimension_pos_of_id_ne_zero F B k.obj k.scalar_simple.id_ne_zero)
    (sourceRows (show C from X))

include sourceRows finite unit in
omit [F.Faithful] in
/-- The same sector expectation splits the original structural inclusion. -/
theorem evenOpeningInclusion_faithful : (inclusion (I) F).Faithful :=
  inclusion_faithful (sectors) (unitSector)

variable (unitaryBraiding : ∀ X Y : C, D.adjoint (β_ X Y).hom = (β_ X Y).inv)
  (sourceBounds : ∀ {X Y : C} (f : X ⟶ Y), ∃ r : ℝ, D.toComplexDagger.SquareBound f r)

local notation "K" => GradeProjectors.evenDaggerFibre G T D F B adjoint tensor unitFibre

/-- The finite structural coend with its positive maximal C⋆ norm. -/
def evenStructuralOpeningNorm : CStarNorm (K).daggerOpened :=
  maximalOpeningNormOfUnitaryCoordinates (DE) D (J) F B adjoint tensor unitFibre
    (fullSubcategoryCenter_preservesAdjoint (P) D)
    (fullSubcategoryCenter_unitUnitary (P) D)
    (fullSubcategoryCenter_tensorUnitary (P) D)
    (fullSubcategoryCenter_passageUnitary (P) D (fun X Y => unitaryBraiding X.obj Y))
    sourceBounds sourceRows (sectors) (unitSector)
    (fun k : SimpleSector E => k.scalar_simple.id_ne_zero)

include unitaryBraiding sourceBounds sourceRows finite unit in
/-- In the actual finite structural opening every cut can be represented
by a self-adjoint projection on the same source object. -/
theorem evenOpenedKaroubi_exists_sameProjection
    (sq : ∀ X, G.Homogeneous X 1 → T.twist.app X ≫ T.twist.app X = 𝟙 X)
    (Q : Karoubi (Opened (I) F)) :
    ∃ cut : Karoubi (Opened (I) F),
      cut.X = Q.X ∧ (K).daggerOpened.adjoint cut.p = cut.p ∧ Nonempty (Q ≅ cut) := by
  let : RigidCategory C := BraidedCategory.rigidCategoryOfLeftRigidCategory
  let N := evenStructuralOpeningNorm G T D F B adjoint tensor unitFibre sourceRows finite unit
    unitaryBraiding sourceBounds
  have fibreFinite (X : E) : FiniteDimensional ℂ (F.obj X : Type) := Module.Finite.of_basis (B X)
  exact N.karoubi_exists_sameProjection Q (G.finiteDimensional_evenOpened_hom T F sq fibreFinite Q.X Q.X)

end SymPlGH.CompactOpening.GradeProjectors
