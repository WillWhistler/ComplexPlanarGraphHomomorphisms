module

public import SymPlGH.Paper.Section17HiddenStructureGroup
public import SymPlGH.Literature.CompactOpeningEvenUnitaryRows
public import SymPlGH.Literature.CompactOpeningOrthogonalSum
public import SymPlGH.Decision.Spaces.Fibres.Ranges

/-!
# Lemma 17.16 (HS1): the wires of grade zero of `S⁺`

Let `S` be symmetry inputs of a palette `C` with a monoidal dagger `d`, whose fibre is faithful and reads the
adjoint, the tensorators and the unit in unitary coordinates, and which has the structural pointed palette. Let `S⁺`
be the completed second opening `Karoubi (Opened (centralImage J) S.fib)`, with the adjoint `dO` of the opening
given by the unitary coordinates. Then (Lemma 17.16, (HS1)):

* `S⁺` is semisimple (`hiddenStructure_semisimple`, from the faithful states of the opening and its finite Hom
  spaces);
* a wire of grade zero of `S⁺` (in `S⁺` every wire is the range of a projection) is a finite direct sum of unit
  wires and of copies of the odd wire `ŏ`, the neutral fermion of Lemma 17.16(b): a simple wire of grade zero whose
  twist, the sign, is `-1` (`gradeZero_decomposition`);
* any two such odd wires are isomorphic: the neutral fermion is unique (`neutralFermion_unique`);
* when the projection of the wire is self-adjoint, the sum can be taken orthogonal: the projections onto the
  summands are the adjoints of their inclusions, each summand a self-adjoint range isomorphic to the unit wire or to
  `ŏ` (`gradeZero_orthogonalDecomposition`).

`hiddenStructure_HS1` states the clause in full.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.OddMoment

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Evaluation.Symmetric SymPlGH.NeutralReconstruction
open scoped Matrix
open Functor.LaxMonoidal (ε)
open Functor.OplaxMonoidal (η)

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

/-- The grading of `S⁺`. -/
abbrev hsGrading : StructuralGrading (Karoubi (Opened (centralImage (D.evenCenter T)) S.fib)) Γ :=
  GradeProjectors.toStructuralGrading
    (GradeProjectors.karoubi (GradeProjectors.opened (D.evenCenter T) S.fib D (D.evenCenter_neutral T)))

/-- The balanced structure (the twist) of `S⁺`. -/
abbrev hsBalanced : (hsGrading S).Balanced :=
  openedKaroubiBalancedOfMonodromySum (D.evenCenter T) S.fib T D (D.evenCenter_neutral T)
    (D.evenCenter_neutral T) (D.evenCenter_even T) (D.evenCenter_passage T) monodromy

/-- A wire isomorphic to a simple wire is simple. -/
theorem scalarSimple_ofIso {K : Type*} [Category K] [Preadditive K] [Linear ℂ K] {X Y : K} (i : X ≅ Y)
    (h : ScalarSimple X) : ScalarSimple Y where
  id_ne_zero z := h.id_ne_zero (by rw [← i.hom_inv_id, ← Category.id_comp i.inv, ← Category.assoc, z,
    Limits.comp_zero, Limits.zero_comp])
  scalar f := by
    obtain ⟨c, hc⟩ := h.scalar (i.hom ≫ f ≫ i.inv)
    refine ⟨c, ?_⟩
    calc f = i.inv ≫ (i.hom ≫ f ≫ i.inv) ≫ i.hom := by simp
      _ = c • 𝟙 Y := by rw [hc, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.inv_hom_id]

/-- A simple object of a category is simple in every full subcategory containing it. -/
theorem scalarSimple_fullSubcategory {K : Type*} [Category K] [Preadditive K] [Linear ℂ K]
    {P : ObjectProperty K} (Y : P.FullSubcategory) (h : ScalarSimple Y.obj) : ScalarSimple Y where
  id_ne_zero z := h.id_ne_zero (congrArg (fun g => g.hom) z)
  scalar f := by
    obtain ⟨c, hc⟩ := h.scalar f.hom
    exact ⟨c, ObjectProperty.hom_ext P (by rw [hc]; rfl)⟩

/-- **The neutral fermion is unique**: two odd wires of grade zero of `S⁺` are isomorphic. -/
theorem neutralFermion_unique (hS : StructuralPointedPalette S)
    (f g : InvertibleLabel (Karoubi (Opened (centralImage (D.evenCenter T)) S.fib)))
    (hf : (hsGrading S).NeutralFermion (hsBalanced S) (openedKaroubiUnit_scalarSimple (D.evenCenter T) S.fib) f)
    (hg : (hsGrading S).NeutralFermion (hsBalanced S) (openedKaroubiUnit_scalarSimple (D.evenCenter T) S.fib) g) :
    f = g := by
  obtain ⟨-, -, kernel, -, -, -⟩ := hS
  rcases kernel with triv | ⟨f₀, -, hall⟩
  · exact absurd (triv f hf.grade_one) hf.ne_one
  · rcases hall f hf.grade_one with h | h
    · exact absurd h hf.ne_one
    rcases hall g hg.grade_one with h' | h'
    · exact absurd h' hg.ne_one
    exact h.trans h'.symm

/-- **A wire of grade zero of `S⁺` is a sum of unit wires and odd wires** `ŏ`, for a semisimple `S⁺`: a finite
direct sum of invertible labels, each the unit or the neutral fermion. -/
theorem gradeZero_decomposition (hS : StructuralPointedPalette S)
    (semisimple : StructuralGrading.Semisimple (C := Karoubi (Opened (centralImage (D.evenCenter T)) S.fib)))
    (W : Karoubi (Opened (centralImage (D.evenCenter T)) S.fib)) (hW : (hsGrading S).homogeneous W 1) :
    ∃ (n : ℕ) (E : FiniteDecomposition
        (fun a : InvertibleLabel (Karoubi (Opened (centralImage (D.evenCenter T)) S.fib)) => a.obj) W n),
      ∀ i, E.label i = 1 ∨
        (hsGrading S).NeutralFermion (hsBalanced S) (openedKaroubiUnit_scalarSimple (D.evenCenter T) S.fib)
          (E.label i) := by
  obtain ⟨inv, -, kernel, -, -, -⟩ := hS
  obtain ⟨n, ⟨Dc⟩⟩ := semisimple W
  let t : ∀ i, TensorInverse (Dc.label i).val := fun i => (inv _ (Dc.label i).property).some
  let φ : ∀ i, (Dc.label i).val ≅ (InvertibleLabel.ofTensorInverse (t i)).obj := fun i =>
    InvertibleLabel.ofTensorInverseIso (t i)
  refine ⟨n,
    { label := fun i => InvertibleLabel.ofTensorInverse (t i)
      into := fun i => (φ i).inv ≫ Dc.into i
      out := fun i => Dc.out i ≫ (φ i).hom
      diagonal := fun i => by
        rw [Category.assoc, ← Category.assoc (Dc.into i), Dc.diagonal i, Category.id_comp, Iso.inv_hom_id]
      offDiagonal := fun i j h => by
        rw [Category.assoc, ← Category.assoc (Dc.into i), Dc.offDiagonal i j h, Limits.zero_comp,
          Limits.comp_zero]
      total := by
        rw [← Dc.total]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Category.assoc, Iso.hom_inv_id_assoc] }, fun i => ?_⟩
  have hom : (hsGrading S).homogeneous (Dc.label i).val 1 :=
    (hsGrading S).retract (Dc.into i) (Dc.out i) (Dc.diagonal i) hW
  have grade : (hsGrading S).labelGrade (openedKaroubiUnit_scalarSimple (D.evenCenter T) S.fib)
      (InvertibleLabel.ofTensorInverse (t i)) = 1 :=
    (hsGrading S).labelGrade_ofTensorInverse _ (t i) hom
  change InvertibleLabel.ofTensorInverse (t i) = 1 ∨ (hsGrading S).NeutralFermion (hsBalanced S)
    (openedKaroubiUnit_scalarSimple (D.evenCenter T) S.fib) (InvertibleLabel.ofTensorInverse (t i))
  rcases kernel with triv | ⟨f, hf, hall⟩
  · exact Or.inl (triv _ grade)
  · rcases hall (InvertibleLabel.ofTensorInverse (t i)) grade with h | h
    · exact Or.inl h
    · rw [h]
      exact Or.inr hf

section Unitary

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

/-- The adjoint of the opening `Opened (centralImage J) S.fib`, from the unitary coordinates of the fibre. -/
abbrev hsDagger : ComplexDagger (Opened (centralImage (D.evenCenter T)) S.fib) :=
  (GradeProjectors.evenDaggerFibre D T d S.fib S.basis adjoint tensor unitFibre).daggerOpened

include d adjoint tensor unitFibre sourceRows finite unit sq in
/-- **`S⁺` is semisimple**: every wire is a finite direct sum of simple wires. -/
theorem hiddenStructure_semisimple :
    StructuralGrading.Semisimple (C := Karoubi (Opened (centralImage (D.evenCenter T)) S.fib)) := by
  let _ : RigidCategory C := BraidedCategory.rigidCategoryOfLeftRigidCategory
  have finiteFibre : ∀ A : D.Even T, FiniteDimensional ℂ (S.fib.obj A : Type) := fun A =>
    Module.Finite.of_basis (S.basis A)
  exact GradeProjectors.evenOpenedKaroubi_semisimple D T S.fib sq finiteFibre
    (hsDagger S d adjoint tensor unitFibre)
    (GradeProjectors.evenOpenedRowStateOfUnitaryCoordinates D T d S.fib S.basis adjoint tensor unitFibre
      sourceRows finite unit)

variable (unitaryBraiding : ∀ X Y : C, d.adjoint (β_ X Y).hom = (β_ X Y).inv)
  (sourceBounds : ∀ {X Y : C} (f : X ⟶ Y), ∃ r : ℝ, d.toComplexDagger.SquareBound f r)

include d adjoint tensor unitFibre sourceRows finite unit sq unitaryBraiding sourceBounds in
/-- **An orthogonal sum**: a wire of grade zero of `S⁺` whose projection is self-adjoint is the orthogonal sum of
self-adjoint ranges, each isomorphic to the unit wire or to the odd wire `ŏ`; the projection onto each summand is the
adjoint of its inclusion. -/
theorem gradeZero_orthogonalDecomposition (hS : StructuralPointedPalette S)
    (W : DaggerKaroubi (hsDagger S d adjoint tensor unitFibre)) (hW : (hsGrading S).homogeneous W.obj 1) :
    ∃ (n : ℕ) (E : FiniteDecomposition
        (fun Y : {Y : DaggerKaroubi (hsDagger S d adjoint tensor unitFibre) // ScalarSimple Y} => Y.val) W n),
      (∀ j, E.out j = (DaggerKaroubi.dagger (hsDagger S d adjoint tensor unitFibre)).adjoint (E.into j)) ∧
      ∀ j, ∃ a : InvertibleLabel (Karoubi (Opened (centralImage (D.evenCenter T)) S.fib)),
        Nonempty ((E.label j).val.obj ≅ a.obj) ∧
        (a = 1 ∨ (hsGrading S).NeutralFermion (hsBalanced S)
          (openedKaroubiUnit_scalarSimple (D.evenCenter T) S.fib) a) := by
  obtain ⟨n, E, hE⟩ := gradeZero_decomposition S hS
    (hiddenStructure_semisimple S d adjoint tensor unitFibre sourceRows finite unit sq) W.obj hW
  have hc := fun i => GradeProjectors.evenOpenedKaroubi_exists_sameProjection D T d S.fib S.basis adjoint tensor
    unitFibre sourceRows finite unit unitaryBraiding sourceBounds sq (E.label i).obj
  choose cut _hX hsa hiso using hc
  let R : Fin n → DaggerKaroubi (hsDagger S d adjoint tensor unitFibre) := fun i => ⟨cut i, hsa i⟩
  let ψ : ∀ i, (E.label i).obj ≅ (R i).obj := fun i => (hiso i).some
  have simple : ∀ i, ScalarSimple (R i) := fun i =>
    scalarSimple_fullSubcategory (R i) (scalarSimple_ofIso (ψ i)
      (InvertibleLabel.scalarSimple_of_tensorInverse (E.label i).inverse
        (openedKaroubiUnit_scalarSimple (D.evenCenter T) S.fib)))
  let E' : FiniteDecomposition
      (fun Y : {Y : DaggerKaroubi (hsDagger S d adjoint tensor unitFibre) // ScalarSimple Y} => Y.val) W n :=
    { label := fun i => ⟨R i, simple i⟩
      into := fun i => ObjectProperty.homMk ((ψ i).inv ≫ E.into i)
      out := fun i => ObjectProperty.homMk (E.out i ≫ (ψ i).hom)
      diagonal := fun i => by
        apply ObjectProperty.hom_ext
        change ((ψ i).inv ≫ E.into i) ≫ (E.out i ≫ (ψ i).hom) = 𝟙 _
        rw [Category.assoc, ← Category.assoc (E.into i), E.diagonal i, Category.id_comp, Iso.inv_hom_id]
      offDiagonal := fun i j h => by
        apply ObjectProperty.hom_ext
        change ((ψ i).inv ≫ E.into i) ≫ (E.out j ≫ (ψ j).hom) = 0
        rw [Category.assoc, ← Category.assoc (E.into i), E.offDiagonal i j h, Limits.zero_comp,
          Limits.comp_zero]
      total := by
        apply (projectionProperty (hsDagger S d adjoint tensor unitFibre)).ι.map_injective
        rw [CategoryTheory.Functor.map_sum, CategoryTheory.Functor.map_id]
        refine Eq.trans ?_ E.total
        refine Finset.sum_congr rfl fun i _ => ?_
        change (E.out i ≫ (ψ i).hom) ≫ ((ψ i).inv ≫ E.into i) = _
        rw [Category.assoc, Iso.hom_inv_id_assoc] }
  obtain ⟨E'', hlabel, horth⟩ := FiniteDecomposition.exists_orthogonal E' (fun k => k.property)
    (fun A => Decision.Spaces.Fibres.rangeRowState A
      (GradeProjectors.evenOpenedRowStateOfUnitaryCoordinates D T d S.fib S.basis adjoint tensor unitFibre
        sourceRows finite unit A.obj.X))
  refine ⟨n, E'', horth, fun j => ⟨E.label j, ?_, hE j⟩⟩
  rw [hlabel]
  exact ⟨(ψ j).symm⟩

include sourceRows finite unit sq unitaryBraiding sourceBounds in
/-- **Lemma 17.16 (HS1)**: in `S⁺` a wire of grade zero, or the range of a projection on one, is the sum of unit
wires and of simple wires of grade zero of the sign `-1` (the twist), which are all isomorphic to one odd wire `ŏ`,
the neutral fermion; the sum is orthogonal for a self-adjoint projection. -/
theorem hiddenStructure_HS1 (hS : StructuralPointedPalette S) :
    (∀ W : Karoubi (Opened (centralImage (D.evenCenter T)) S.fib), (hsGrading S).homogeneous W 1 →
      ∃ (n : ℕ) (E : FiniteDecomposition
          (fun a : InvertibleLabel (Karoubi (Opened (centralImage (D.evenCenter T)) S.fib)) => a.obj) W n),
        ∀ i, E.label i = 1 ∨
          (hsGrading S).NeutralFermion (hsBalanced S) (openedKaroubiUnit_scalarSimple (D.evenCenter T) S.fib)
            (E.label i)) ∧
    (∀ f g : InvertibleLabel (Karoubi (Opened (centralImage (D.evenCenter T)) S.fib)),
      (hsGrading S).NeutralFermion (hsBalanced S) (openedKaroubiUnit_scalarSimple (D.evenCenter T) S.fib) f →
      (hsGrading S).NeutralFermion (hsBalanced S) (openedKaroubiUnit_scalarSimple (D.evenCenter T) S.fib) g →
      f = g) ∧
    (∀ W : DaggerKaroubi (hsDagger S d adjoint tensor unitFibre), (hsGrading S).homogeneous W.obj 1 →
      ∃ (n : ℕ) (E : FiniteDecomposition
          (fun Y : {Y : DaggerKaroubi (hsDagger S d adjoint tensor unitFibre) // ScalarSimple Y} => Y.val) W n),
        (∀ j, E.out j = (DaggerKaroubi.dagger (hsDagger S d adjoint tensor unitFibre)).adjoint (E.into j)) ∧
        ∀ j, ∃ a : InvertibleLabel (Karoubi (Opened (centralImage (D.evenCenter T)) S.fib)),
          Nonempty ((E.label j).val.obj ≅ a.obj) ∧
          (a = 1 ∨ (hsGrading S).NeutralFermion (hsBalanced S)
            (openedKaroubiUnit_scalarSimple (D.evenCenter T) S.fib) a)) :=
  ⟨gradeZero_decomposition S hS (hiddenStructure_semisimple S d adjoint tensor unitFibre sourceRows finite unit sq),
    neutralFermion_unique S hS,
    gradeZero_orthogonalDecomposition S d adjoint tensor unitFibre sourceRows finite unit sq unitaryBraiding
      sourceBounds hS⟩

end Unitary

end SymPlGH.Paper.OddMoment
