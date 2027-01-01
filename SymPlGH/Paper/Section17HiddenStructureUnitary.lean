module

public import SymPlGH.Paper.Section17HiddenStructureGradeZero
public import SymPlGH.Evaluation.Ordinary.Palette.StructuralStandardCup

/-!
# Lemma 17.16(b) and (HS1): isomorphic simple wires are unitarily isomorphic

In the setting of `Section17HiddenStructureGradeZero` (symmetry inputs with unitary coordinates of a faithful fibre
and the structural pointed palette), two wires of `S⁺` are isomorphic in the sense of Section 17.6 when there is a map
`u` between them with `u* u = 1` and `u u* = 1`. On the self-adjoint ranges (`DaggerKaroubi`, with the adjoint of the
unitary coordinates):

* a simple wire isomorphic to a wire is unitarily isomorphic to it (`hiddenStructure_unitary_of_iso`), so the
  isomorphism types of simple wires of Lemma 17.16(b) are the same for both notions;
* every invertible label `a` has a self-adjoint representative `hsLabel a` (`labelObj`);
* (HS1) a wire of grade zero with a self-adjoint projection is the orthogonal sum of simple wires, each unitarily
  isomorphic to the representative of the unit or of the neutral fermion `ŏ`
  (`gradeZero_unitaryDecomposition`, `hiddenStructure_HS1_unitary`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.OddMoment

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Evaluation.Symmetric SymPlGH.NeutralReconstruction
open SymPlGH.Evaluation.Ordinary.Palette
open Functor.LaxMonoidal (ε)
open Functor.OplaxMonoidal (η)
open scoped Matrix

universe u v w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C]
  [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [LeftRigidCategory C]
  [IsIdempotentComplete C]
variable {Γ : Type w} [CommGroup Γ] [Fintype Γ] {D : GradeProjectors C Γ}
  {T : D.toStructuralGrading.Balanced}
  {monodromy : ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom =
    ∑ a, ∑ b, T.phase a b • ((D.projection a).app X ⊗ₘ (D.projection b).app Y)}
variable (S : SymmetryInput D T monodromy)

attribute [local instance] hsOpenedMonoidal hsOpenedPreadditive hsOpenedLinear hsOpenedLeftRigid hsOpenedBraided
  hsKaroubiMonoidal hsKaroubiLinear hsKaroubiPreadditive hsKaroubiMonoidalLinear hsKaroubiLeftRigid
  hsKaroubiBraided

variable (d : MonoidalDagger C) [S.fib.Faithful]
  (adjoint : ∀ {X Y : D.Even T} (f : X ⟶ Y),
    physicalMapRead S.fib (S.basis Y) (S.basis X) ((D.evenDagger T d).adjoint f) =
      (physicalMapRead S.fib (S.basis X) (S.basis Y) f)ᴴ)
  (tensor : ∀ X Y, (tensoratorMatrix S.fib S.basis X Y)ᴴ * tensoratorMatrix S.fib S.basis X Y = 1)
  (unitFibre : ∀ v : S.fib.obj (𝟙_ (D.Even T)), (η S.fib v : ℂ) =
    star ((S.basis (𝟙_ (D.Even T))).equivFun (ε S.fib (1 : ℂ))) ⬝ᵥ (S.basis (𝟙_ (D.Even T))).equivFun v)
  (sourceRows : ∀ X : C, d.toComplexDagger.RowState X) (finite : SymPlGH.HasFinDimHom (D.Even T))
  (unit : ScalarSimple (𝟙_ C))
  (sq : ∀ X, D.Homogeneous X 1 → T.twist.app X ≫ T.twist.app X = 𝟙 X)
  (unitaryBraiding : ∀ X Y : C, d.adjoint (β_ X Y).hom = (β_ X Y).inv)
  (sourceBounds : ∀ {X Y : C} (f : X ⟶ Y), ∃ r : ℝ, d.toComplexDagger.SquareBound f r)

/-- The self-adjoint representative of an invertible label of `S⁺`. -/
abbrev hsLabel (a : InvertibleLabel (Karoubi (Opened (centralImage (D.evenCenter T)) S.fib))) :
    DaggerKaroubi (hsDagger S d adjoint tensor unitFibre) :=
  labelObj S d S.basis adjoint tensor unitFibre unitaryBraiding sourceRows finite unit sourceBounds sq a

include sourceRows finite unit in
/-- **Isomorphic simple wires are unitarily isomorphic**: a simple self-adjoint range of `S⁺` isomorphic to another
has a map `u` to it with `u u* = 1` and `u* u = 1`. -/
theorem hiddenStructure_unitary_of_iso {Y W : DaggerKaroubi (hsDagger S d adjoint tensor unitFibre)}
    (hY : ScalarSimple Y) (e : Y ≅ W) :
    ∃ u : Y ⟶ W, u ≫ (DaggerKaroubi.dagger (hsDagger S d adjoint tensor unitFibre)).adjoint u = 𝟙 Y ∧
      (DaggerKaroubi.dagger (hsDagger S d adjoint tensor unitFibre)).adjoint u ≫ u = 𝟙 W := by
  obtain ⟨s, h₁, h₂⟩ := exists_unitary_of_iso (hsDagger S d adjoint tensor unitFibre) hY
    (GradeProjectors.evenOpenedRowStateOfUnitaryCoordinates D T d S.fib S.basis adjoint tensor unitFibre
      sourceRows finite unit Y.obj.X) e
  exact ⟨s • e.hom, h₁, h₂⟩

include sourceRows finite unit sq unitaryBraiding sourceBounds in
/-- A simple self-adjoint range isomorphic to a label is unitarily isomorphic to its self-adjoint representative. -/
theorem hiddenStructure_unitary_to_label {Y : DaggerKaroubi (hsDagger S d adjoint tensor unitFibre)}
    (hY : ScalarSimple Y) (a : InvertibleLabel (Karoubi (Opened (centralImage (D.evenCenter T)) S.fib)))
    (e : Y.obj ≅ a.obj) :
    ∃ u : Y ⟶ hsLabel S d adjoint tensor unitFibre sourceRows finite unit sq unitaryBraiding sourceBounds a,
      u ≫ (DaggerKaroubi.dagger (hsDagger S d adjoint tensor unitFibre)).adjoint u = 𝟙 Y ∧
      (DaggerKaroubi.dagger (hsDagger S d adjoint tensor unitFibre)).adjoint u ≫ u = 𝟙 _ :=
  hiddenStructure_unitary_of_iso S d adjoint tensor unitFibre sourceRows finite unit hY
    ((projectionProperty (hsDagger S d adjoint tensor unitFibre)).isoMk
      (e ≪≫ labelIso S d S.basis adjoint tensor unitFibre unitaryBraiding sourceRows finite unit sourceBounds sq a))

include sourceRows finite unit sq unitaryBraiding sourceBounds in
/-- **(HS1), orthogonal and unitary**: a wire of grade zero of `S⁺` with a self-adjoint projection is the orthogonal
sum of simple self-adjoint ranges, the projection onto each summand the adjoint of its inclusion, each summand
unitarily isomorphic to the representative of the unit or of the neutral fermion `ŏ`. -/
theorem gradeZero_unitaryDecomposition (hS : StructuralPointedPalette S)
    (W : DaggerKaroubi (hsDagger S d adjoint tensor unitFibre)) (hW : (hsGrading S).homogeneous W.obj 1) :
    ∃ (n : ℕ) (E : FiniteDecomposition
        (fun Y : {Y : DaggerKaroubi (hsDagger S d adjoint tensor unitFibre) // ScalarSimple Y} => Y.val) W n),
      (∀ j, E.out j = (DaggerKaroubi.dagger (hsDagger S d adjoint tensor unitFibre)).adjoint (E.into j)) ∧
      ∀ j, ∃ a : InvertibleLabel (Karoubi (Opened (centralImage (D.evenCenter T)) S.fib)),
        (∃ u : (E.label j).val ⟶
            hsLabel S d adjoint tensor unitFibre sourceRows finite unit sq unitaryBraiding sourceBounds a,
          u ≫ (DaggerKaroubi.dagger (hsDagger S d adjoint tensor unitFibre)).adjoint u = 𝟙 _ ∧
          (DaggerKaroubi.dagger (hsDagger S d adjoint tensor unitFibre)).adjoint u ≫ u = 𝟙 _) ∧
        (a = 1 ∨ (hsGrading S).NeutralFermion (hsBalanced S)
          (openedKaroubiUnit_scalarSimple (D.evenCenter T) S.fib) a) := by
  obtain ⟨n, E, horth, hlab⟩ := gradeZero_orthogonalDecomposition S d adjoint tensor unitFibre sourceRows finite
    unit sq unitaryBraiding sourceBounds hS W hW
  refine ⟨n, E, horth, fun j => ?_⟩
  obtain ⟨a, ⟨e⟩, ha⟩ := hlab j
  exact ⟨a, hiddenStructure_unitary_to_label S d adjoint tensor unitFibre sourceRows finite unit sq unitaryBraiding
    sourceBounds (E.label j).property a e, ha⟩

/-- **Lemma 17.16(b) and (HS1) with unitary isomorphisms**, as a proposition: isomorphic simple self-adjoint ranges of
`S⁺` are unitarily isomorphic, and a wire of grade zero with a self-adjoint projection is the orthogonal sum of simple
self-adjoint ranges, each unitarily isomorphic to the representative of the unit or of the neutral fermion. -/
def UnitaryClause : Prop :=
  (∀ Y W : DaggerKaroubi (hsDagger S d adjoint tensor unitFibre), ScalarSimple Y → Nonempty (Y ≅ W) →
    ∃ u : Y ⟶ W, u ≫ (DaggerKaroubi.dagger (hsDagger S d adjoint tensor unitFibre)).adjoint u = 𝟙 Y ∧
      (DaggerKaroubi.dagger (hsDagger S d adjoint tensor unitFibre)).adjoint u ≫ u = 𝟙 W) ∧
  ∀ W : DaggerKaroubi (hsDagger S d adjoint tensor unitFibre), (hsGrading S).homogeneous W.obj 1 →
    ∃ (n : ℕ) (E : FiniteDecomposition
        (fun Y : {Y : DaggerKaroubi (hsDagger S d adjoint tensor unitFibre) // ScalarSimple Y} => Y.val) W n),
      (∀ j, E.out j = (DaggerKaroubi.dagger (hsDagger S d adjoint tensor unitFibre)).adjoint (E.into j)) ∧
      ∀ j, ∃ a : InvertibleLabel (Karoubi (Opened (centralImage (D.evenCenter T)) S.fib)),
        (∃ u : (E.label j).val ⟶
            hsLabel S d adjoint tensor unitFibre sourceRows finite unit sq unitaryBraiding sourceBounds a,
          u ≫ (DaggerKaroubi.dagger (hsDagger S d adjoint tensor unitFibre)).adjoint u = 𝟙 _ ∧
          (DaggerKaroubi.dagger (hsDagger S d adjoint tensor unitFibre)).adjoint u ≫ u = 𝟙 _) ∧
        (a = 1 ∨ (hsGrading S).NeutralFermion (hsBalanced S)
          (openedKaroubiUnit_scalarSimple (D.evenCenter T) S.fib) a)

/-- **Lemma 17.16(b) and (HS1) with unitary isomorphisms** (`UnitaryClause`). -/
theorem hiddenStructure_HS1_unitary (hS : StructuralPointedPalette S) :
    UnitaryClause S d adjoint tensor unitFibre sourceRows finite unit sq unitaryBraiding sourceBounds :=
  ⟨fun _ _ hY ⟨e⟩ => hiddenStructure_unitary_of_iso S d adjoint tensor unitFibre sourceRows finite unit hY e,
    gradeZero_unitaryDecomposition S d adjoint tensor unitFibre sourceRows finite unit sq unitaryBraiding
      sourceBounds hS⟩

end SymPlGH.Paper.OddMoment
