module

public import SymPlGH.Evaluation.Ordinary.Palette.StructuralCutTransport
public import SymPlGH.Evaluation.Symmetric.FermionSelectionPointFree

/-!
# Lemma 17.16 (HS2): equations of `S⁺` hold for their images

Let a palette `P` receive the structural category `C` along a dagger tensor functor `A`, let the even neutral part be
opened in both by the fibre of symmetry inputs `Ssym` with unitary coordinates, with a comparison `τ` of the central
functors that preserves the sector passages, and let the comparison `H` of the openings preserve the adjoints. Let
`𝔈` be the completion of the projections of the palette opening by a tensor-contractive C⋆ norm `N`, with a selected
orbit `S` whose labels are the images of the invertible labels of `S⁺ = Karoubi (Opened (centralImage J) Ssym.fib)`.
Then (Lemma 17.16, (HS2)) the passage from `S⁺` to `𝔈`:

* on all of `S⁺` is the functor `Φ = liftFunctor H ⋙ completedProjectionFunctor`, monoidal, additive and linear, so it
  respects composition, identities, sums, scalars and juxtaposition and every equation between maps of `S⁺` holds
  for their images; it carries each invertible label to the label of the orbit and each simple wire to a wire
  isomorphic to a label;
* on the self-adjoint ranges of `S⁺` it is the functor `Ψ = structuralLift ⋙ toCompleted`, a dagger tensor functor,
  additive and linear, so it also respects adjoints; `Ψ W ≅ Φ W` for every self-adjoint range `W`, and `Ψ` carries
  the self-adjoint representative of each label to a wire isomorphic to the label of the orbit.

`hiddenStructure_HS2` states the clause.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.OddMoment

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.CompactOpening.GradeProjectors SymPlGH.Evaluation.Symmetric
open SymPlGH.NeutralReconstruction SymPlGH.ComplexDagger SymPlGH.Decision.Spaces
open SymPlGH.Evaluation.Ordinary.Palette
open Functor.LaxMonoidal (ε μ)
open Functor.OplaxMonoidal (η δ)
open scoped Matrix

universe w

variable {C : Type} [Category.{0} C] [MonoidalCategory C] [BraidedCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [LeftRigidCategory C] [IsIdempotentComplete C]
  {Γ : Type} [CommGroup Γ] [Fintype Γ] {G : GradeProjectors C Γ} {T : G.toStructuralGrading.Balanced}
  {monodromy : ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom =
    ∑ a, ∑ b, T.phase a b • ((G.projection a).app X ⊗ₘ (G.projection b).app Y)}
  (Ssym : SymmetryInput G T monodromy) (d : MonoidalDagger C)

attribute [local instance] SymmetryInput.braided SymmetryInput.additive SymmetryInput.linear

variable [Ssym.fib.Faithful]
  (fibreAdjoint : ∀ {X Y : G.Even T} (f : X ⟶ Y),
    physicalMapRead Ssym.fib (Ssym.basis Y) (Ssym.basis X) ((G.evenDagger T d).adjoint f) =
      (physicalMapRead Ssym.fib (Ssym.basis X) (Ssym.basis Y) f)ᴴ)
  (fibreTensor : ∀ X Y, (tensoratorMatrix Ssym.fib Ssym.basis X Y)ᴴ * tensoratorMatrix Ssym.fib Ssym.basis X Y = 1)
  (fibreUnit : ∀ v : Ssym.fib.obj (𝟙_ (G.Even T)), (η Ssym.fib v : ℂ) =
    star ((Ssym.basis (𝟙_ (G.Even T))).equivFun (ε Ssym.fib (1 : ℂ))) ⬝ᵥ
      (Ssym.basis (𝟙_ (G.Even T))).equivFun v)
  (unitaryBraiding : ∀ X Y : C, d.adjoint (β_ X Y).hom = (β_ X Y).inv)

attribute [local instance] readingCutOpenedMonoidal readingCutOpenedPreadditive readingCutOpenedLinear
  readingCutInclusion
attribute [local instance] gradeSplitInst1 gradeSplitInst2 gradeSplitInst3 gradeSplitInst4 gradeSplitInst5
  gradeSplitInst6 gradeSplitInst7 gradeSplitInst8 gradeSplitInst9 gradeSplitInst10 gradeSplitInst11

local instance hsPassageProjectionMonoidal : (projectionProperty
    (structuralOpenedDagger Ssym d Ssym.basis fibreAdjoint fibreTensor fibreUnit
      unitaryBraiding).toComplexDagger).IsMonoidal :=
  DaggerKaroubi.projection_monoidal _

variable {P : Type} [Category.{0} P] [MonoidalCategory P] [Preadditive P] [Linear ℂ P]
  [MonoidalPreadditive P] [MonoidalLinear ℂ P] {dPal : MonoidalDagger P}
  (A : C ⥤ P) [A.Monoidal] [A.Additive] [A.Linear ℂ]
  {J' : G.Even T ⥤ Center P} [J'.Braided]
  (τ : centralImage J' ≅ centralImage (GradeProjectors.evenCenter G T) ⋙ A) [hτ : NatTrans.IsMonoidal τ.hom]
  [hpass : Fact (PreservesSectorPassage (K := A) (J := GradeProjectors.evenCenter G T) (J' := J') τ)]
  {dE : MonoidalDagger (G.Even T)} (Kf : DaggerFibre dE dPal (centralImage J') Ssym.fib)
  (passageUnitary : ∀ (X : G.Even T) (Y : P), dPal.adjoint (centralPassage J' X Y).hom =
    (centralPassage J' X Y).inv)
  (N : CStarNorm (daggerMonoidalOpened Kf passageUnitary).toComplexDagger) [hN : N.TensorContractive]

attribute [local instance] readingCutCompletedMonoidal readingCutCompletedPreadditive readingCutCompletedLinear
  readingCutToCompleted readingCutNKaroubiLinear readingCutNKaroubiMonoidal readingCutNKaroubiPreadditive
  readingCutNKaroubiMonoidalLinear readingCutProjectionMonoidal readingCutProjectionIncl
  readingCutDCProjectionMonoidal readingCutProjectionContractive readingCutProjectionCompleted
  readingCutProjectionCompletedPreadditive readingCutProjectionCompletedLinear readingCutProjectionToCompleted
attribute [local instance] structuralMapMonoidal
attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear

variable (hA : DaggerTensorFunctor d dPal A)
  (hH : ∀ {X Y : Opened (centralImage (GradeProjectors.evenCenter G T)) Ssym.fib} (f : X ⟶ Y),
    (mapOpened (centralImage (GradeProjectors.evenCenter G T)) (centralImage J') A τ Ssym.fib).map
        ((structuralOpenedDagger Ssym d Ssym.basis fibreAdjoint fibreTensor fibreUnit unitaryBraiding).adjoint f) =
      (daggerMonoidalOpened Kf passageUnitary).adjoint
        ((mapOpened (centralImage (GradeProjectors.evenCenter G T)) (centralImage J') A τ Ssym.fib).map f))
  (S : CompletedOrbitSelection (completedProjectionNorm N)
    (InvertibleLabel (Karoubi (Opened (centralImage (GradeProjectors.evenCenter G T)) Ssym.fib))))
  (sourceRows : ∀ X : C, d.toComplexDagger.RowState X) (finite : SymPlGH.HasFinDimHom (G.Even T))
  (unit : ScalarSimple (𝟙_ C))
  (sourceBounds : ∀ {X Y : C} (f : X ⟶ Y), ∃ r : ℝ, d.toComplexDagger.SquareBound f r)
  (sq : ∀ X, G.Homogeneous X 1 → T.twist.app X ≫ T.twist.app X = 𝟙 X)

/-- The passage `Φ` from `S⁺` to `𝔈`. -/
abbrev hsPassage : Karoubi (Opened (centralImage (GradeProjectors.evenCenter G T)) Ssym.fib) ⥤
    (completedProjectionNorm N).Completed :=
  IdempotentCompletion.liftFunctor
      (mapOpened (centralImage (GradeProjectors.evenCenter G T)) (centralImage J') A τ Ssym.fib) ⋙
    completedProjectionFunctor (daggerMonoidalOpened Kf passageUnitary) N

set_option maxHeartbeats 2000000 in
/-- The tensor structure of `Φ`. -/
@[instance_reducible]
def hsPassageMonoidal : (hsPassage Ssym A τ Kf passageUnitary N).Monoidal := by
  let H := mapOpened (centralImage (GradeProjectors.evenCenter G T)) (centralImage J') A τ Ssym.fib
  let _ : H.Monoidal := structuralMapMonoidal Ssym A τ
  let _ := IdempotentCompletion.liftFunctorMonoidal H
  let _ := completedProjectionFunctorMonoidal (daggerMonoidalOpened Kf passageUnitary) N
  exact inferInstanceAs ((IdempotentCompletion.liftFunctor H ⋙
    completedProjectionFunctor (daggerMonoidalOpened Kf passageUnitary) N).Monoidal)

theorem hsPassage_additive : (hsPassage Ssym A τ Kf passageUnitary N).Additive :=
  completedImage_additive G T Ssym.fib A J' τ Kf passageUnitary N

theorem hsPassage_linear : (hsPassage Ssym A τ Kf passageUnitary N).Linear ℂ := by
  let H := mapOpened (centralImage (GradeProjectors.evenCenter G T)) (centralImage J') A τ Ssym.fib
  have : (IdempotentCompletion.liftFunctor H).Linear ℂ :=
    ⟨fun f z => Karoubi.hom_ext _ _ (H.map_smul z f.f)⟩
  have : (completedProjectionFunctor (daggerMonoidalOpened Kf passageUnitary) N).Linear ℂ := by
    let _ : N.completedProjectionEquivalence.inverse.Additive :=
      CStarNorm.completedProjectionEquivalence_inverseAdditive N
    let _ : N.completedProjectionEquivalence.inverse.Linear ℂ :=
      Equivalence.inverseLinear ℂ N.completedProjectionEquivalence
    let _ : (IdempotentCompletion.liftFunctor N.toCompleted).Additive := karoubi_lift_additive N.toCompleted
    let _ : (IdempotentCompletion.liftFunctor N.toCompleted).Linear ℂ :=
      ⟨fun f z => Karoubi.hom_ext _ _ (N.toCompleted.map_smul z f.f)⟩
    exact inferInstanceAs ((IdempotentCompletion.liftFunctor N.toCompleted ⋙
      N.completedProjectionEquivalence.inverse ⋙ (completedProjectionNorm N).toCompleted).Linear ℂ)
  exact inferInstanceAs ((IdempotentCompletion.liftFunctor H ⋙
    completedProjectionFunctor (daggerMonoidalOpened Kf passageUnitary) N).Linear ℂ)

attribute [local instance] structuralLiftMonoidal

/-- **Lemma 17.16 (HS2)**, as a proposition: the passage `Φ` from `S⁺` to `𝔈` is monoidal, additive and linear, so every equation
between maps of `S⁺` holds for their images; it carries the invertible labels of `S⁺` to the labels of the orbit and
every simple wire of `S⁺` to a wire isomorphic to a label. On the self-adjoint ranges of `S⁺` the passage is the
dagger tensor functor `Ψ` (`structuralLift`, additive and linear) followed by the completion, itself a dagger tensor
functor, so it also respects adjoints; it agrees with `Φ` up to isomorphism, and it carries the self-adjoint
representative of each label to a wire isomorphic to the label of the orbit. -/
def HS2Clause : Prop :=
    Nonempty (hsPassage Ssym A τ Kf passageUnitary N).Monoidal ∧
      (hsPassage Ssym A τ Kf passageUnitary N).Additive ∧ (hsPassage Ssym A τ Kf passageUnitary N).Linear ℂ ∧
      (∀ Y : Karoubi (Opened (centralImage (GradeProjectors.evenCenter G T)) Ssym.fib), ScalarSimple Y →
        ∃ a, Nonempty ((hsPassage Ssym A τ Kf passageUnitary N).obj Y ≅ S.labels.obj a)) ∧
      DaggerTensorFunctor (DaggerKaroubi.monoidalDagger
          (structuralOpenedDagger Ssym d Ssym.basis fibreAdjoint fibreTensor fibreUnit unitaryBraiding))
        (DaggerKaroubi.monoidalDagger (CStarNorm.monoidalDaggerCompleted (daggerMonoidalOpened Kf passageUnitary) N hN))
        (structuralLift Ssym d Ssym.basis fibreAdjoint fibreTensor fibreUnit unitaryBraiding A τ Kf passageUnitary N
          hA hH) ∧
      (structuralLift Ssym d Ssym.basis fibreAdjoint fibreTensor fibreUnit unitaryBraiding A τ Kf passageUnitary N
        hA hH).Additive ∧
      (structuralLift Ssym d Ssym.basis fibreAdjoint fibreTensor fibreUnit unitaryBraiding A τ Kf passageUnitary N
        hA hH).Linear ℂ ∧
      (∀ W, Nonempty ((completedProjectionNorm N).toCompleted.obj ((structuralLift Ssym d Ssym.basis fibreAdjoint
        fibreTensor fibreUnit unitaryBraiding A τ Kf passageUnitary N hA hH).obj W) ≅
          (hsPassage Ssym A τ Kf passageUnitary N).obj W.obj)) ∧
      (∀ a, Nonempty ((completedProjectionNorm N).toCompleted.obj ((structuralLift Ssym d Ssym.basis fibreAdjoint
        fibreTensor fibreUnit unitaryBraiding A τ Kf passageUnitary N hA hH).obj (labelObj Ssym d Ssym.basis
          fibreAdjoint fibreTensor fibreUnit unitaryBraiding sourceRows finite unit sourceBounds sq a)) ≅
        S.labels.obj a))

include sourceRows finite unit sourceBounds sq in
/-- **Lemma 17.16 (HS2)** (`HS2Clause`). -/
theorem hiddenStructure_HS2 (hS : StructuralPointedPalette Ssym)
    (hL : ∀ x, S.labels.obj x = (completedProjectionFunctor (daggerMonoidalOpened Kf passageUnitary) N).obj
      ((IdempotentCompletion.liftFunctor (mapOpened (centralImage (GradeProjectors.evenCenter G T))
        (centralImage J') A τ Ssym.fib)).obj x.obj)) :
    HS2Clause Ssym d fibreAdjoint fibreTensor fibreUnit unitaryBraiding A τ Kf passageUnitary N hA hH S sourceRows
      finite unit sourceBounds sq := by
  refine ⟨⟨hsPassageMonoidal Ssym A τ Kf passageUnitary N⟩, hsPassage_additive Ssym A τ Kf passageUnitary N,
    hsPassage_linear Ssym A τ Kf passageUnitary N, fun Y hY => ?_,
    structuralLift_daggerTensor Ssym d Ssym.basis fibreAdjoint fibreTensor fibreUnit unitaryBraiding A τ Kf
      passageUnitary N hA hH,
    structuralLift_additive Ssym d Ssym.basis fibreAdjoint fibreTensor fibreUnit unitaryBraiding A τ Kf
      passageUnitary N hA hH,
    structuralLift_linear Ssym d Ssym.basis fibreAdjoint fibreTensor fibreUnit unitaryBraiding A τ Kf
      passageUnitary N hA hH, fun W => ?_,
    structuralLabel_iso Ssym d Ssym.basis fibreAdjoint fibreTensor fibreUnit unitaryBraiding A τ Kf passageUnitary
      N hA hH sourceRows finite unit sourceBounds sq S hL⟩
  · obtain ⟨inv⟩ := hS.1 Y hY
    refine ⟨InvertibleLabel.ofTensorInverse inv, ?_⟩
    rw [hL]
    exact ⟨(hsPassage Ssym A τ Kf passageUnitary N).mapIso (InvertibleLabel.ofTensorInverseIso inv)⟩
  · exact ⟨(completedProjectionNorm N).toCompleted.mapIso ((projectionProperty N.dagger).isoMk
      (N.completedProjectionEquivalence.counitIso.app _).symm)⟩

omit hA hH in
/-- **Lemma 17.16 (HS2)** at a comparison of the openings that preserves the adjoints, as a proposition: `A` is a
dagger tensor functor, the comparison `H` of the openings preserves the adjoints, and `HS2Clause` holds. -/
def HS2ClauseAt : Prop :=
  ∃ (hA' : DaggerTensorFunctor d dPal A)
    (hH' : ∀ {X Y : Opened (centralImage (GradeProjectors.evenCenter G T)) Ssym.fib} (f : X ⟶ Y),
      (mapOpened (centralImage (GradeProjectors.evenCenter G T)) (centralImage J') A τ Ssym.fib).map
          ((structuralOpenedDagger Ssym d Ssym.basis fibreAdjoint fibreTensor fibreUnit unitaryBraiding).adjoint f) =
        (daggerMonoidalOpened Kf passageUnitary).adjoint
          ((mapOpened (centralImage (GradeProjectors.evenCenter G T)) (centralImage J') A τ Ssym.fib).map f)),
    HS2Clause Ssym d fibreAdjoint fibreTensor fibreUnit unitaryBraiding A τ Kf passageUnitary N hA' hH' S sourceRows
      finite unit sourceBounds sq

end SymPlGH.Paper.OddMoment
