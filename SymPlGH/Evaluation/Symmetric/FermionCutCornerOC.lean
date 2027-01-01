module

public import SymPlGH.Evaluation.Symmetric.FermionCutNormalize
public import SymPlGH.Evaluation.Symmetric.IsometricSummandHalfBraiding
public import SymPlGH.Evaluation.Symmetric.LabelIsometry
public import SymPlGH.Evaluation.Symmetric.OrbitPointedLabels

/-!
# The half-braiding of a central summand at the pointed cut category, normalized at the cut

See Lemma 17.16 (the half-braiding `c_(f,-)` of the fermion of the pointed cut category, natural for every morphism,
`c_(f,f) = -1`; the fibre is
standard). Let a summand `⟨Z, a⟩` of a monoidal C⋆ category have a central idempotent `a` for a unitary
half-braiding of `Z`. The comparison of its completed projection corner with `Z` passes to a split monomorphism of
trivial corners of the pointed cut category, whose square is a square there. As the Hom spaces of the pointed cut
category are finite-dimensional and resolved by labels, an invertible endomorphism `h` makes `h` followed by the
comparison an isometry onto the range of the image of `a` (`exists_cutNormalizer`). Along it the image of the summand
carries the unitary half-braiding of `isometricSummandHalfBraiding` (`cutSummandHalfBraidingC`) with self-passage `-1`
when `a ⊗ a` has self-passage `-1`, and the square carried along it satisfies the centre condition.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger UniformSpace

universe u

variable {C : Type u} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  (D : MonoidalDagger C) (N : CStarNorm D.toComplexDagger) [T : N.TensorContractive]

/-- The monoidal structure on `N.Completed`. -/
local instance cutOCCornerCompletedMonoidal : MonoidalCategory N.Completed := N.monoidalCompleted T
/-- The tensor product on `N.Completed` is additive in each variable. -/
local instance cutOCCornerCompletedPreadditive : MonoidalPreadditive N.Completed := N.monoidal_completed_preadditive
/-- The tensor product on `N.Completed` is `ℂ`-linear in each variable. -/
local instance cutOCCornerCompletedLinear : MonoidalLinear ℂ N.Completed := N.monoidal_completed_linear
/-- `Karoubi N.Completed` is a `ℂ`-linear category. -/
local instance cutOCCornerKaroubiLinear : Linear ℂ (Karoubi N.Completed) := karoubiLinear ℂ
/-- The monoidal structure on `Karoubi N.Completed`. -/
local instance cutOCCornerKaroubiMonoidal : MonoidalCategory (Karoubi N.Completed) := IdempotentCompletion.monoidal
/-- The tensor product on `Karoubi N.Completed` is additive in each variable. -/
local instance cutOCCornerKaroubiPreadditive : MonoidalPreadditive (Karoubi N.Completed) :=
  karoubi_monoidal_preadditive
/-- The tensor product on `Karoubi N.Completed` is `ℂ`-linear in each variable. -/
local instance cutOCCornerKaroubiMonoidalLinear : MonoidalLinear ℂ (Karoubi N.Completed) := karoubi_monoidal_linear

local notation "DC" => CStarNorm.monoidalDaggerCompleted D N T

/-- The property `projectionProperty N.dagger` contains the unit and is closed under the tensor
    product. -/
local instance cutOCCornerProjectionMonoidal : (projectionProperty N.dagger).IsMonoidal :=
  DaggerKaroubi.projection_monoidal (DC)

local notation "M" => completedProjectionNorm N
local notation "DK" => DaggerKaroubi.monoidalDagger (DC)

/-- The tensor product on `M` does not increase norms. -/
local instance cutOCCornerProjectionTensor : (M).TensorContractive := completedProjectionNorm_tensorContractive D N
/-- The monoidal structure on `(M).Completed`. -/
local instance cutOCCornerProjectionCompletedMonoidal : MonoidalCategory (M).Completed :=
  (M).monoidalCompleted (cutOCCornerProjectionTensor D N)
/-- The tensor product on `(M).Completed` is additive in each variable. -/
local instance cutOCCornerProjectionCompletedPreadditive : MonoidalPreadditive (M).Completed :=
  (M).monoidal_completed_preadditive
/-- The tensor product on `(M).Completed` is `ℂ`-linear in each variable. -/
local instance cutOCCornerProjectionCompletedLinear : MonoidalLinear ℂ (M).Completed :=
  (M).monoidal_completed_linear

variable {Ab : Type} [Group Ab] (S : CompletedOrbitSelection (completedProjectionNorm N) Ab)

/-- The identity of every object of the completion of `M` splits as a finite sum through the labels
    `S.labels.obj`. -/
local instance cutOCCornerResolves : HasFiniteLabelResolutions (M) S.labels.obj := S.resolves

local notation "J" => completedOrbitIdeal (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "O" => CategoryTheory.Quotient (closedOrbitRel (J))
local notation "q" => CategoryTheory.Quotient.functor (closedOrbitRel (J))
local notation "Dq" => completedOrbitMonoidalDagger (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "OC" => OrbitCut (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
  S.labels.tensorIso S.point
local notation "DOC" => orbitCutDagger (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
  S.labels.tensorIso S.point

/-- `closedOrbitRel (J)` is a congruence on morphisms. -/
local instance cutOCCornerCongruence : Congruence (closedOrbitRel (J)) :=
  completedOrbitCongruence (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The relation `closedOrbitRel (J)` is stable under whiskering. -/
local instance cutOCCornerStable : CategoryTheory.Quotient.WhiskerStable (closedOrbitRel (J)) :=
  completed_orbit_whisker_stable (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point S.resolves
/-- The monoidal structure on `O`. -/
local instance cutOCCornerMonoidal : MonoidalCategory (O) :=
  completedOrbitMonoidal (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The tensor product on `O` is additive in each variable. -/
local instance cutOCCornerPreadditive : MonoidalPreadditive (O) :=
  completed_orbit_monoidal_preadditive (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The tensor product on `O` is `ℂ`-linear in each variable. -/
local instance cutOCCornerLinear : MonoidalLinear ℂ (O) :=
  completed_orbit_monoidal_linear (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The monoidal structure on `Karoubi (O)`. -/
local instance cutOCCornerOKaroubiMonoidal : MonoidalCategory (Karoubi (O)) := IdempotentCompletion.monoidal
/-- `Karoubi (O)` is a `ℂ`-linear category. -/
local instance cutOCCornerOKaroubiLinear : Linear ℂ (Karoubi (O)) := karoubiLinear ℂ
/-- The tensor product on `Karoubi (O)` is additive in each variable. -/
local instance cutOCCornerOKaroubiPreadditive : MonoidalPreadditive (Karoubi (O)) := karoubi_monoidal_preadditive
/-- The tensor product on `Karoubi (O)` is `ℂ`-linear in each variable. -/
local instance cutOCCornerOKaroubiMonoidalLinear : MonoidalLinear ℂ (Karoubi (O)) := karoubi_monoidal_linear
/-- The property `projectionProperty (Dq).toComplexDagger` contains the unit and is closed under
    the tensor product. -/
local instance cutOCCornerCutProjectionMonoidal : (projectionProperty (Dq).toComplexDagger).IsMonoidal :=
  DaggerKaroubi.projection_monoidal (Dq)

variable {Z : C} {a : Z ⟶ Z} (ha : a ≫ a = a)
  {b : HalfBraiding Z} (hbu : ∀ U, D.adjoint (b.β U).hom = (b.β U).inv)
  (hac : ∀ U, (a ▷ U) ≫ (b.β U).hom = (b.β U).hom ≫ (U ◁ a))

/-- The object of the summand as a trivial projection corner of the completion. -/
abbrev cutObjectK (Z : C) : DaggerKaroubi N.dagger := trivialCorner (DC) (N.toCompleted.obj Z)

/-- The image of the object of the summand in the orbit quotient. -/
abbrev cutObjectO (Z : C) : O := (q).obj ((M).toCompleted.obj (cutObjectK D N Z))

/-- The half-braiding of the image of the object in the orbit quotient. -/
def cutObjectHalfBraidingO (b : HalfBraiding Z) : HalfBraiding (cutObjectO D N S Z) :=
  CategoryTheory.Quotient.quotientHalfBraiding (closedOrbitRel (J))
    (CStarNorm.completedHalfBraiding (D := DK) (M) (T := cutOCCornerProjectionTensor D N)
      (cornerHalfBraiding (DC) (N.completedHalfBraiding b)))

include hbu in
/-- The half-braiding of the cut object is unitary. -/
theorem cutObjectHalfBraidingO_unitary (U : O) :
    (Dq).adjoint ((cutObjectHalfBraidingO D N S b).β U).hom = ((cutObjectHalfBraidingO D N S b).β U).inv := by
  have hK := cornerHalfBraiding_unitary (DC) (N.completedHalfBraiding b) (N.completedHalfBraiding_unitary b hbu)
  have hM := fun U => CStarNorm.completedHalfBraiding_unitary (D := DK) (M) (T := cutOCCornerProjectionTensor D N)
    (cornerHalfBraiding (DC) (N.completedHalfBraiding b)) hK U
  have e : ∀ {X Y : (M).Completed} (k : X ⟶ Y), S.dagger.adjoint k = (M).dagger.adjoint k := fun k => by
    rw [S.dagger_eq]
  exact @CategoryTheory.Quotient.quotientHalfBraiding_unitary_of _ _ _ (closedOrbitRel (J)) _ _
    (fun {_ _} g => (Dq).adjoint g) (fun {_ _} g => S.dagger.adjoint g)
    (fun g => completedOrbitAdjoint_map (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
      S.labels.unitIso S.labels.tensorIso S.point g)
    _ (fun U => (e _).trans (hM U)) U

/-- The idempotent of the summand at the trivial corner of the completion. -/
abbrev cutIdemK : cutObjectK D N Z ⟶ cutObjectK D N Z :=
  ObjectProperty.homMk ((toKaroubi N.Completed).map (N.toCompleted.map a))

/-- The idempotent of the summand in the orbit quotient. -/
abbrev cutIdemO : cutObjectO D N S Z ⟶ cutObjectO D N S Z := (q).map ((M).toCompleted.map (cutIdemK D N (a := a)))

set_option maxHeartbeats 2000000 in
include hac in
/-- The cut idempotent is central. -/
theorem cutIdemO_central (U : O) :
    (cutIdemO D N S (a := a) ▷ U) ≫ ((cutObjectHalfBraidingO D N S b).β U).hom =
      ((cutObjectHalfBraidingO D N S b).β U).hom ≫ (U ◁ cutIdemO D N S (a := a)) := by
  have hK := cornerHalfBraiding_central (DC) (N.completedHalfBraiding b) (N.completed_central hac)
  have hM := CStarNorm.completed_central (D := DK) (M) (T := cutOCCornerProjectionTensor D N) hK
  have h := CategoryTheory.Quotient.quotient_central (closedOrbitRel (J)) hM U
  exact h

/-- The comparison of the completed projection corner of the summand with the trivial corner of the object. -/
abbrev cutCompK : summandCorner D N ha ⟶ cutObjectK D N Z :=
  isometryHom (DC) (summandComp D N ha) (summandComp_p D N ha)

/-- Its inverse on the range of the idempotent. -/
abbrev cutCompInvK : cutObjectK D N Z ⟶ summandCorner D N ha :=
  ObjectProperty.homMk ⟨(summandIso D N ha).inv.f, by erw [Category.id_comp, Karoubi.comp_p]⟩

/-- The cut comparison followed by its inverse is the identity. -/
theorem cutCompK_inv : cutCompK D N ha ≫ cutCompInvK D N ha = 𝟙 _ := by
  apply ObjectProperty.hom_ext
  apply Karoubi.hom_ext
  exact summandComp_inv D N ha

/-- The inverse cut comparison followed by the comparison is the cut idempotent. -/
theorem cutCompInvK_comp : cutCompInvK D N ha ≫ cutCompK D N ha = cutIdemK D N (a := a) := by
  apply ObjectProperty.hom_ext
  apply Karoubi.hom_ext
  exact summandInv_comp D N ha

/-- The cut comparison absorbs the cut idempotent. -/
theorem cutCompK_idem : cutCompK D N ha ≫ cutIdemK D N (a := a) = cutCompK D N ha := by
  apply ObjectProperty.hom_ext
  apply Karoubi.hom_ext
  exact summandComp_a D N ha

/-- The comparison in the orbit quotient. -/
abbrev cutCompO : (q).obj (cutSummandL D N ha) ⟶ cutObjectO D N S Z := (q).map ((M).toCompleted.map (cutCompK D N ha))

/-- Its inverse on the range of the idempotent in the orbit quotient. -/
abbrev cutCompInvO : cutObjectO D N S Z ⟶ (q).obj (cutSummandL D N ha) :=
  (q).map ((M).toCompleted.map (cutCompInvK D N ha))

/-- The cut comparison in the orbit cut followed by its inverse is the identity. -/
theorem cutCompO_inv : cutCompO D N S ha ≫ cutCompInvO D N S ha = 𝟙 _ := by
  rw [← Functor.map_comp, ← Functor.map_comp, cutCompK_inv, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id]

/-- The inverse cut comparison in the orbit cut followed by the comparison is the cut idempotent. -/
theorem cutCompInvO_comp : cutCompInvO D N S ha ≫ cutCompO D N S ha = cutIdemO D N S (a := a) := by
  rw [← Functor.map_comp, ← Functor.map_comp, cutCompInvK_comp]

/-- The cut comparison in the orbit cut absorbs the cut idempotent. -/
theorem cutCompO_idem : cutCompO D N S ha ≫ cutIdemO D N S (a := a) = cutCompO D N S ha := by
  rw [← Functor.map_comp, ← Functor.map_comp, cutCompK_idem]

set_option maxHeartbeats 3000000 in
/-- **A normalizer of the comparison at the pointed cut category** (Lemma 17.16): an invertible endomorphism
`h` of the image of the summand making `h ≫ u` an isometry, `h† ≫ h` inverting the square of the comparison `u`. -/
theorem exists_cutNormalizer
    (squares : ∀ {W X : (M).Completed} (f : W ⟶ X), ∃ g : W ⟶ W, f ≫ (M).dagger.adjoint f = g ≫ (M).dagger.adjoint g) :
    ∃ h : (q).obj (cutSummandL D N ha) ⟶ (q).obj (cutSummandL D N ha), IsIso h ∧
      (h ≫ cutCompO D N S ha) ≫ (Dq).adjoint (h ≫ cutCompO D N S ha) = 𝟙 _ ∧
      (cutCompO D N S ha ≫ (Dq).adjoint (cutCompO D N S ha)) ≫ (Dq).adjoint h ≫ h = 𝟙 _ := by
  have := S.finiteLabels
  have hPL := orbitCut_pointedLabels (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point squares
  have hfin := hPL.1
  obtain ⟨Lab, _, _, ⟨PL⟩⟩ := hPL.2
  let X : OC := trivialCorner (Dq) ((q).obj (cutSummandL D N ha))
  let Y : OC := trivialCorner (Dq) (cutObjectO D N S Z)
  have : FiniteDimensional ℂ (X ⟶ X) := hfin X X
  let uC : X ⟶ Y := ObjectProperty.homMk ((toKaroubi (O)).map (cutCompO D N S ha))
  let θC : Y ⟶ X := ObjectProperty.homMk ((toKaroubi (O)).map (cutCompInvO D N S ha))
  have huθ : uC ≫ θC = 𝟙 X := by
    apply ObjectProperty.hom_ext
    apply Karoubi.hom_ext
    exact cutCompO_inv D N S ha
  obtain ⟨kM, hkM⟩ := squares ((M).toCompleted.map (cutCompK D N ha))
  let kC : X ⟶ X := ObjectProperty.homMk ((toKaroubi (O)).map ((q).map kM))
  have e : ∀ {X Y : (M).Completed} (k : X ⟶ Y), S.dagger.adjoint k = (M).dagger.adjoint k := fun k => by
    rw [S.dagger_eq]
  have hk : uC ≫ (DOC).adjoint uC = kC ≫ (DOC).adjoint kC := by
    apply ObjectProperty.hom_ext
    apply Karoubi.hom_ext
    change (q).map ((M).toCompleted.map (cutCompK D N ha)) ≫
        (q).map (S.dagger.adjoint ((M).toCompleted.map (cutCompK D N ha))) =
      (q).map kM ≫ (q).map (S.dagger.adjoint kM)
    rw [← Functor.map_comp, ← Functor.map_comp, e, e, hkM]
  obtain ⟨hC, hhk, hkh, hiso, hinv⟩ := PL.exists_isometry_of_splitMono huθ hk
  refine ⟨hC.hom.f, ⟨kC.hom.f, ?_, ?_⟩, ?_, ?_⟩
  · exact congrArg (fun t => t.hom.f) hhk
  · exact congrArg (fun t => t.hom.f) hkh
  · exact congrArg (fun t => t.hom.f) hiso
  · exact congrArg (fun t => t.hom.f) hinv

/-- The normalized cut map is idempotent. -/
theorem cutNormalized_idem {h : (q).obj (cutSummandL D N ha) ⟶ (q).obj (cutSummandL D N ha)} :
    (h ≫ cutCompO D N S ha) ≫ cutIdemO D N S (a := a) = h ≫ cutCompO D N S ha := by
  rw [Category.assoc, cutCompO_idem]

set_option maxHeartbeats 800000 in
/-- For an isometric `h`, the cut idempotent followed by the Gram map of the normalized cut map is
    the cut idempotent. -/
theorem cutNormalized_range {h : (q).obj (cutSummandL D N ha) ⟶ (q).obj (cutSummandL D N ha)}
    (hinv : (cutCompO D N S ha ≫ (Dq).adjoint (cutCompO D N S ha)) ≫ (Dq).adjoint h ≫ h = 𝟙 _) :
    cutIdemO D N S (a := a) ≫ (Dq).adjoint (h ≫ cutCompO D N S ha) ≫ (h ≫ cutCompO D N S ha) =
      cutIdemO D N S (a := a) := by
  have hinv' : cutCompO D N S ha ≫ (Dq).adjoint (cutCompO D N S ha) ≫ (Dq).adjoint h ≫ h = 𝟙 _ := by
    simpa only [Category.assoc] using hinv
  rw [← cutCompInvO_comp D N S ha, (Dq).adjoint_comp]
  simp only [Category.assoc]
  rw [reassoc_of% hinv']

set_option maxHeartbeats 1000000 in
/-- **The half-braiding of the image of a central summand at the pointed cut category**, along the normalized
comparison. -/
def cutSummandHalfBraidingC {h : (q).obj (cutSummandL D N ha) ⟶ (q).obj (cutSummandL D N ha)}
    (hiso : (h ≫ cutCompO D N S ha) ≫ (Dq).adjoint (h ≫ cutCompO D N S ha) = 𝟙 _)
    (hinv : (cutCompO D N S ha ≫ (Dq).adjoint (cutCompO D N S ha)) ≫ (Dq).adjoint h ≫ h = 𝟙 _) :
    HalfBraiding (trivialCorner (Dq) ((q).obj (cutSummandL D N ha))) :=
  isometricSummandHalfBraiding (Dq) (cutObjectHalfBraidingO_unitary D N S hbu) (cutIdemO_central D N S hac)
    (P := trivialCorner (Dq) ((q).obj (cutSummandL D N ha))) (h ≫ cutCompO D N S ha) (Category.id_comp _) hiso
    (cutNormalized_idem D N S ha) (cutNormalized_range D N S ha hinv)

/-- **The normalized half-braiding of the image of a central summand is unitary.** -/
theorem cutSummandHalfBraidingC_unitary {h : (q).obj (cutSummandL D N ha) ⟶ (q).obj (cutSummandL D N ha)}
    (hiso : (h ≫ cutCompO D N S ha) ≫ (Dq).adjoint (h ≫ cutCompO D N S ha) = 𝟙 _)
    (hinv : (cutCompO D N S ha ≫ (Dq).adjoint (cutCompO D N S ha)) ≫ (Dq).adjoint h ≫ h = 𝟙 _) (U : OC) :
    (DOC).adjoint ((cutSummandHalfBraidingC D N S ha hbu hac hiso hinv).β U).hom =
      ((cutSummandHalfBraidingC D N S ha hbu hac hiso hinv).β U).inv :=
  isometricSummandHalfBraiding_unitary (Dq) _ _ _ _ _ _ _ U

end SymPlGH.Evaluation.Symmetric
