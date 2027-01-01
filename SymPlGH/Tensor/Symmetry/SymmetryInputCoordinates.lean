module

public import SymPlGH.Tensor.Symmetry.SymmetryInputPowers

/-!
# The symmetry inputs with the unitary coordinates of the even fibre

See Section 17. The proof of
`exists_symmetryInput_of_powers` builds the braided fibre of the even neutral part from a unitary
super fibre with trivial parities. Its coordinates are unitary: the reading of the adjoint is the
conjugate transpose, the tensorator matrices are unitary, and the unit reading is the
normalized unit vector. These are the inputs of the selection of the completed palette
(`selectEvenCompletedPaletteOfSourceCurl`). `exists_evenUnitaryCoordinates_of_powers` returns them
together with the symmetry inputs built from the same fibre, the faithfulness of the fibre, the
faithfulness of the second opening and the semisimplicity of its completion.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Tensor.Symmetry

open CategoryTheory MonoidalCategory Limits Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening
open SymPlGH.Evaluation.Symmetric SymPlGH.NeutralReconstruction
open Functor.LaxMonoidal (ε)
open Functor.OplaxMonoidal (η)
open scoped Matrix Kronecker TensorProduct

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C]
  [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [LeftRigidCategory C]
  [IsIdempotentComplete C] [RightRigidCategory C]
  {Γ : Type*} [CommGroup Γ] [Fintype Γ] (D : GradeProjectors C Γ)
  (T : D.toStructuralGrading.Balanced)
  (monodromy : ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom =
    ∑ a, ∑ b, T.phase a b • ((D.projection a).app X ⊗ₘ (D.projection b).app Y))

/-- **The symmetry inputs with the unitary coordinates of the even fibre** (for Lemma 17.16): the
braided fibre of the symmetry inputs is faithful, and in its
bases the adjoint reads as the conjugate transpose, the tensorators are unitary and the unit is
the normalized unit vector; the second opening is faithful and its completion semisimple. -/
theorem exists_evenUnitaryCoordinates_of_powers (d : MonoidalDagger C)
    (unitaryBraiding : ∀ X Y : C, d.adjoint (β_ X Y).hom = (β_ X Y).inv)
    (sourceBounds : ∀ {X Y : C} (f : X ⟶ Y), ∃ r : ℝ, d.toComplexDagger.SquareBound f r)
    (sourceRows : ∀ X : C, d.toComplexDagger.RowState X) (finite : SymPlGH.HasFinDimHom (D.Even T))
    (unit : ScalarSimple (𝟙_ C)) (V0 : D.Even T) (gen : SimpleRetracts V0)
    (exchanged : ∃ P : ConjugatePair (D.evenDagger T d) V0, P.r ≫ (β_ P.dual V0).hom = P.s)
    (sq : ∀ X, D.Homogeneous X 1 → T.twist.app X ≫ T.twist.app X = 𝟙 X)
    (canonical : ∀ X : C, D.Homogeneous X 1 → T.twist.app X =
      rightTensorCurl (η_ X (Xᘁ)) (d.adjoint (η_ X (Xᘁ))) (β_ X X).hom) :
    ∃ S : SymmetryInput D T monodromy,
      S.fib.Faithful ∧
      (∀ {X Y : D.Even T} (f : X ⟶ Y),
        physicalMapRead S.fib (S.basis Y) (S.basis X) ((D.evenDagger T d).adjoint f) =
          (physicalMapRead S.fib (S.basis X) (S.basis Y) f)ᴴ) ∧
      (∀ X Y, (tensoratorMatrix S.fib S.basis X Y)ᴴ * tensoratorMatrix S.fib S.basis X Y = 1) ∧
      (∀ v : S.fib.obj (𝟙_ (D.Even T)), (η S.fib v : ℂ) =
        star ((S.basis (𝟙_ (D.Even T))).equivFun (ε S.fib (1 : ℂ))) ⬝ᵥ
          (S.basis (𝟙_ (D.Even T))).equivFun v) ∧
      (inclusion (centralImage (D.evenCenter T)) S.fib).Faithful ∧
      letI := karoubiLinear (C := Opened (centralImage (D.evenCenter T)) S.fib) ℂ
      StructuralGrading.Semisimple (C := Karoubi (Opened (centralImage (D.evenCenter T)) S.fib)) := by
  obtain ⟨ω, -, hall⟩ := exists_unitarySuperFibre_of_powers (D.evenDagger T d)
    (GradeProjectors.evenBraiding_adjoint D T d unitaryBraiding)
    (fun X => GradeProjectors.evenRowState D T d (sourceRows X.obj)) finite
    (GradeProjectors.evenUnit_scalarSimple D T unit) V0 gen
  have hγ := hall exchanged
  let F := ω.toFunctor
  let _ : F.Braided := ω.braidedOf hγ
  let B := stdBasisFun ω
  have adjoint : ∀ {X Y : D.Even T} (f : X ⟶ Y),
      physicalMapRead F (B Y) (B X) ((D.evenDagger T d).adjoint f) =
        (physicalMapRead F (B X) (B Y) f)ᴴ := by
    intro X Y f
    rw [physicalMapRead_toFunctor, physicalMapRead_toFunctor, ω.map_adjoint]
  have tensor : ∀ X Y, (tensoratorMatrix F B X Y)ᴴ * tensoratorMatrix F B X Y = 1 := by
    intro X Y
    rw [tensoratorMatrix_toFunctor]
    exact (ω.j_unitary X Y).1
  have unitFibre := unitFibre_toFunctor ω
  let K := GradeProjectors.evenDaggerFibre D T d F B adjoint tensor unitFibre
  let passage := fullSubcategoryCenter_passageUnitary (D.evenProperty T) d
    (fun X Y => unitaryBraiding X.obj Y)
  let O := Opened (centralImage (D.evenCenter T)) F
  let _ : MonoidalCategory O := monoidalOpened (D.evenCenter T) F
  let dO : MonoidalDagger O := daggerMonoidalOpened K passage
  let rows : ∀ X : O, dO.toComplexDagger.RowState X := fun X =>
    GradeProjectors.evenOpenedRowStateOfUnitaryCoordinates D T d F B adjoint tensor unitFibre
      sourceRows finite unit X
  have projections : ∀ Q : Karoubi O, ∃ R : Karoubi O, R.X = Q.X ∧ dO.adjoint R.p = R.p ∧
      Nonempty (Q ≅ R) := fun Q =>
    GradeProjectors.evenOpenedKaroubi_exists_sameProjection D T d F B adjoint tensor unitFibre
      sourceRows finite unit unitaryBraiding sourceBounds sq Q
  have finiteFibre : ∀ A : D.Even T, FiniteDimensional ℂ (F.obj A : Type) := fun A =>
    Module.Finite.of_basis (B A)
  have semisimple := by
    let _ : RigidCategory C := BraidedCategory.rigidCategoryOfLeftRigidCategory
    exact GradeProjectors.evenOpenedKaroubi_semisimple D T F sq finiteFibre dO.toComplexDagger rows
  have preserves : ∀ {X Y : C} (f : X ⟶ Y), dO.adjoint ((inclusion (centralImage
      (D.evenCenter T)) F).map f) = (inclusion (centralImage (D.evenCenter T)) F).map
        (d.toComplexDagger.adjoint f) := fun f => K.daggerOpened_source f
  have curl := evenFibre_normalizedOddCurl_of_canonical D T F dO (rows _) projections
    (fun X h => opened_rightCurl_eq_of_source D T F d.toComplexDagger dO preserves (canonical X h))
    sq monodromy B semisimple
  exact ⟨{ fib := F, braided := ω.braidedOf hγ, dim := ω.n, basis := B, curl := curl },
    inferInstanceAs F.Faithful, adjoint, tensor, unitFibre,
    GradeProjectors.evenOpeningInclusion_faithful D T d F (sourceRows := sourceRows)
      (finite := finite) (unit := unit), semisimple⟩

/-- **The even unitary coordinates**: symmetry inputs whose braided fibre is faithful, reads the
adjoint as the conjugate transpose, has unitary tensorators and the normalized unit vector, with a
faithful second opening whose completion is semisimple. -/
def EvenUnitaryCoordinates (d : MonoidalDagger C) : Prop :=
  ∃ S : SymmetryInput D T monodromy,
    S.fib.Faithful ∧
    (∀ {X Y : D.Even T} (f : X ⟶ Y),
      physicalMapRead S.fib (S.basis Y) (S.basis X) ((D.evenDagger T d).adjoint f) =
        (physicalMapRead S.fib (S.basis X) (S.basis Y) f)ᴴ) ∧
    (∀ X Y, (tensoratorMatrix S.fib S.basis X Y)ᴴ * tensoratorMatrix S.fib S.basis X Y = 1) ∧
    (∀ v : S.fib.obj (𝟙_ (D.Even T)), (η S.fib v : ℂ) =
      star ((S.basis (𝟙_ (D.Even T))).equivFun (ε S.fib (1 : ℂ))) ⬝ᵥ
        (S.basis (𝟙_ (D.Even T))).equivFun v) ∧
    (inclusion (centralImage (D.evenCenter T)) S.fib).Faithful ∧
    letI := karoubiLinear (C := Opened (centralImage (D.evenCenter T)) S.fib) ℂ
    StructuralGrading.Semisimple (C := Karoubi (Opened (centralImage (D.evenCenter T)) S.fib))

/-- **The even unitary coordinates exist** under the hypotheses of
`exists_evenUnitaryCoordinates_of_powers`. -/
theorem evenUnitaryCoordinates_of_powers (d : MonoidalDagger C)
    (unitaryBraiding : ∀ X Y : C, d.adjoint (β_ X Y).hom = (β_ X Y).inv)
    (sourceBounds : ∀ {X Y : C} (f : X ⟶ Y), ∃ r : ℝ, d.toComplexDagger.SquareBound f r)
    (sourceRows : ∀ X : C, d.toComplexDagger.RowState X) (finite : SymPlGH.HasFinDimHom (D.Even T))
    (unit : ScalarSimple (𝟙_ C)) (V0 : D.Even T) (gen : SimpleRetracts V0)
    (exchanged : ∃ P : ConjugatePair (D.evenDagger T d) V0, P.r ≫ (β_ P.dual V0).hom = P.s)
    (sq : ∀ X, D.Homogeneous X 1 → T.twist.app X ≫ T.twist.app X = 𝟙 X)
    (canonical : ∀ X : C, D.Homogeneous X 1 → T.twist.app X =
      rightTensorCurl (η_ X (Xᘁ)) (d.adjoint (η_ X (Xᘁ))) (β_ X X).hom) :
    EvenUnitaryCoordinates D T monodromy d :=
  exists_evenUnitaryCoordinates_of_powers D T monodromy d unitaryBraiding sourceBounds sourceRows
    finite unit V0 gen exchanged sq canonical

end SymPlGH.Tensor.Symmetry
