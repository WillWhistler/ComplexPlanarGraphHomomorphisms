module

public import SymPlGH.Evaluation.Symmetric.FermionCutCornerOC
public import SymPlGH.Evaluation.Symmetric.CentreAdjoint

/-!
# The unitary centre square of the normalized summand at the pointed cut category

See Lemma 17.16: `c_(f,f) = -1`, and a unitary `epsilon : f ⊗ f → 1` with `epsilon ⊗ I_f = I_f ⊗ epsilon`, a centre
morphism; `End_(Z(C_2))(1) = k`.
A square `ε_Q` of a central summand `⟨Z, a⟩` passes to the orbit quotient with its inverse on the range of `a`
(`cutSquareInvO_comp`, `cutSquareO_comp_inv`) and with the centre condition (`cutObjectO_centre`). Along the normalized
comparison it gives a square of the image of the summand at the pointed cut category with the centre condition, an
isomorphism (`cutCentreSquare`). Its norm `ε† ε` is a transparent endomorphism of the unit, hence a positive scalar
when the transparent endomorphisms of the unit are scalars, so a scalar multiple is a unitary centre square, and the
normalized half-braiding is a fermion half-braiding for it (`exists_cutSummandFermionBraiding`).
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
local instance cutOCSquareCompletedMonoidal : MonoidalCategory N.Completed := N.monoidalCompleted T
/-- The tensor product on `N.Completed` is additive in each variable. -/
local instance cutOCSquareCompletedPreadditive : MonoidalPreadditive N.Completed := N.monoidal_completed_preadditive
/-- The tensor product on `N.Completed` is `ℂ`-linear in each variable. -/
local instance cutOCSquareCompletedLinear : MonoidalLinear ℂ N.Completed := N.monoidal_completed_linear
/-- `Karoubi N.Completed` is a `ℂ`-linear category. -/
local instance cutOCSquareKaroubiLinear : Linear ℂ (Karoubi N.Completed) := karoubiLinear ℂ
/-- The monoidal structure on `Karoubi N.Completed`. -/
local instance cutOCSquareKaroubiMonoidal : MonoidalCategory (Karoubi N.Completed) := IdempotentCompletion.monoidal
/-- The tensor product on `Karoubi N.Completed` is additive in each variable. -/
local instance cutOCSquareKaroubiPreadditive : MonoidalPreadditive (Karoubi N.Completed) :=
  karoubi_monoidal_preadditive
/-- The tensor product on `Karoubi N.Completed` is `ℂ`-linear in each variable. -/
local instance cutOCSquareKaroubiMonoidalLinear : MonoidalLinear ℂ (Karoubi N.Completed) := karoubi_monoidal_linear

local notation "DC" => CStarNorm.monoidalDaggerCompleted D N T

/-- The property `projectionProperty N.dagger` contains the unit and is closed under the tensor
    product. -/
local instance cutOCSquareProjectionMonoidal : (projectionProperty N.dagger).IsMonoidal :=
  DaggerKaroubi.projection_monoidal (DC)

local notation "M" => completedProjectionNorm N
local notation "DK" => DaggerKaroubi.monoidalDagger (DC)

/-- The tensor product on `M` does not increase norms. -/
local instance cutOCSquareProjectionTensor : (M).TensorContractive := completedProjectionNorm_tensorContractive D N
/-- The monoidal structure on `(M).Completed`. -/
local instance cutOCSquareProjectionCompletedMonoidal : MonoidalCategory (M).Completed :=
  (M).monoidalCompleted (cutOCSquareProjectionTensor D N)
/-- The tensor product on `(M).Completed` is additive in each variable. -/
local instance cutOCSquareProjectionCompletedPreadditive : MonoidalPreadditive (M).Completed :=
  (M).monoidal_completed_preadditive
/-- The tensor product on `(M).Completed` is `ℂ`-linear in each variable. -/
local instance cutOCSquareProjectionCompletedLinear : MonoidalLinear ℂ (M).Completed :=
  (M).monoidal_completed_linear

variable {Ab : Type} [Group Ab] (S : CompletedOrbitSelection (completedProjectionNorm N) Ab)

/-- The identity of every object of the completion of `M` splits as a finite sum through the labels
    `S.labels.obj`. -/
local instance cutOCSquareResolves : HasFiniteLabelResolutions (M) S.labels.obj := S.resolves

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
local instance cutOCSquareCongruence : Congruence (closedOrbitRel (J)) :=
  completedOrbitCongruence (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The relation `closedOrbitRel (J)` is stable under whiskering. -/
local instance cutOCSquareStable : CategoryTheory.Quotient.WhiskerStable (closedOrbitRel (J)) :=
  completed_orbit_whisker_stable (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point S.resolves
/-- The monoidal structure on `O`. -/
local instance cutOCSquareMonoidal : MonoidalCategory (O) :=
  completedOrbitMonoidal (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The tensor product on `O` is additive in each variable. -/
local instance cutOCSquarePreadditive : MonoidalPreadditive (O) :=
  completed_orbit_monoidal_preadditive (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The tensor product on `O` is `ℂ`-linear in each variable. -/
local instance cutOCSquareLinear : MonoidalLinear ℂ (O) :=
  completed_orbit_monoidal_linear (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The monoidal structure on `Karoubi (O)`. -/
local instance cutOCSquareOKaroubiMonoidal : MonoidalCategory (Karoubi (O)) := IdempotentCompletion.monoidal
/-- `Karoubi (O)` is a `ℂ`-linear category. -/
local instance cutOCSquareOKaroubiLinear : Linear ℂ (Karoubi (O)) := karoubiLinear ℂ
/-- The tensor product on `Karoubi (O)` is additive in each variable. -/
local instance cutOCSquareOKaroubiPreadditive : MonoidalPreadditive (Karoubi (O)) := karoubi_monoidal_preadditive
/-- The tensor product on `Karoubi (O)` is `ℂ`-linear in each variable. -/
local instance cutOCSquareOKaroubiMonoidalLinear : MonoidalLinear ℂ (Karoubi (O)) := karoubi_monoidal_linear
/-- The property `projectionProperty (Dq).toComplexDagger` contains the unit and is closed under
    the tensor product. -/
local instance cutOCSquareCutProjectionMonoidal : (projectionProperty (Dq).toComplexDagger).IsMonoidal :=
  DaggerKaroubi.projection_monoidal (Dq)

variable {Z : C} {a : Z ⟶ Z} (ha : a ≫ a = a)
  {b : HalfBraiding Z} (hbu : ∀ U, D.adjoint (b.β U).hom = (b.β U).inv)
  (hac : ∀ U, (a ▷ U) ≫ (b.β U).hom = (b.β U).hom ≫ (U ◁ a))


/-- `Karoubi C` is a `ℂ`-linear category. -/
local instance cutOCSquareSourceLinear : Linear ℂ (Karoubi C) := karoubiLinear ℂ
/-- The monoidal structure on `Karoubi C`. -/
local instance cutOCSquareSourceMonoidal : MonoidalCategory (Karoubi C) := IdempotentCompletion.monoidal

/-- The square of the object in the orbit quotient, carried from a square of the object. -/
abbrev cutSquareO (e : Z ⊗ Z ⟶ 𝟙_ C) : cutObjectO D N S Z ⊗ cutObjectO D N S Z ⟶ 𝟙_ (O) :=
  (q).map ((M).toCompleted.map (cornerSquare (DC) (N.toCompleted.map e)))

/-- The inverse square at the trivial corner of the completion, carried from an arrow into `Z ⊗ Z`. -/
abbrev cutSquareInvK (e' : 𝟙_ C ⟶ Z ⊗ Z) : 𝟙_ (DaggerKaroubi N.dagger) ⟶ cutObjectK D N Z ⊗ cutObjectK D N Z :=
  ObjectProperty.homMk ((toKaroubi N.Completed).map (N.toCompleted.map e') ≫
    (IdempotentCompletion.includeTensorIso _ _).inv)

/-- The inverse square in the orbit quotient. -/
abbrev cutSquareInvO (e' : 𝟙_ C ⟶ Z ⊗ Z) : 𝟙_ (O) ⟶ cutObjectO D N S Z ⊗ cutObjectO D N S Z :=
  (q).map ((M).toCompleted.map (cutSquareInvK D N e'))

variable (εQ : (⟨Z, a, ha⟩ : Karoubi C) ⊗ ⟨Z, a, ha⟩ ≅ 𝟙_ (Karoubi C))

/-- The inverse cut square followed by the corner square is the identity. -/
theorem cutSquareInvK_comp :
    cutSquareInvK D N εQ.inv.f ≫ cornerSquare (DC) (N.toCompleted.map εQ.hom.f) = 𝟙 _ := by
  apply ObjectProperty.hom_ext
  apply Karoubi.hom_ext
  change ((toKaroubi N.Completed).map (N.toCompleted.map εQ.inv.f) ≫
    (IdempotentCompletion.includeTensorIso _ _).inv).f ≫ (cornerSquare (DC) (N.toCompleted.map εQ.hom.f)).hom.f = 𝟙 _
  erw [Karoubi.comp_f, IdempotentCompletion.includeTensorIso_inv_f, toKaroubi_map_f, cornerSquare_f]
  erw [Category.comp_id]
  have e : εQ.inv.f ≫ εQ.hom.f = 𝟙 _ := by rw [← Karoubi.comp_f, εQ.inv_hom_id]; rfl
  erw [← CategoryTheory.Functor.map_comp, e, CategoryTheory.Functor.map_id]
  rfl

/-- The corner square followed by the inverse cut square is the cut idempotent. -/
theorem cornerSquare_comp_cutSquareInvK :
    cornerSquare (DC) (N.toCompleted.map εQ.hom.f) ≫ cutSquareInvK D N εQ.inv.f =
      cutIdemK D N (a := a) ⊗ₘ cutIdemK D N (a := a) := by
  apply ObjectProperty.hom_ext
  apply Karoubi.hom_ext
  change (cornerSquare (DC) (N.toCompleted.map εQ.hom.f)).hom.f ≫ ((toKaroubi N.Completed).map
    (N.toCompleted.map εQ.inv.f) ≫ (IdempotentCompletion.includeTensorIso _ _).inv).f =
      N.toCompleted.map a ⊗ₘ N.toCompleted.map a
  have e1 : (cornerSquare (DC) (N.toCompleted.map εQ.hom.f)).hom.f = N.toCompleted.map εQ.hom.f := cornerSquare_f _ _
  have e2 : ((toKaroubi N.Completed).map (N.toCompleted.map εQ.inv.f) ≫
      (IdempotentCompletion.includeTensorIso (N.toCompleted.obj Z) (N.toCompleted.obj Z)).inv).f =
      N.toCompleted.map εQ.inv.f := by
    erw [Karoubi.comp_f, IdempotentCompletion.includeTensorIso_inv_f, toKaroubi_map_f]
    exact Category.comp_id _
  erw [e1, e2]
  have e : εQ.hom.f ≫ εQ.inv.f = a ⊗ₘ a := by rw [← Karoubi.comp_f, εQ.hom_inv_id]; rfl
  exact ((N.toCompleted.map_comp _ _).symm.trans (congrArg N.toCompleted.map e)).trans
    (N.toCompleted_tensorHom a a).symm

/-- The inverse cut square in the orbit cut followed by the cut square is the identity. -/
theorem cutSquareInvO_comp : cutSquareInvO D N S εQ.inv.f ≫ cutSquareO D N S εQ.hom.f = 𝟙 _ := by
  have h := cutSquareInvK_comp D N ha εQ
  have h1 := (M).toCompleted.map_comp (cutSquareInvK D N εQ.inv.f) (cornerSquare (DC) (N.toCompleted.map εQ.hom.f))
  have h2 := (q).map_comp ((M).toCompleted.map (cutSquareInvK D N εQ.inv.f))
    ((M).toCompleted.map (cornerSquare (DC) (N.toCompleted.map εQ.hom.f)))
  have h3 := congrArg (fun t => (q).map ((M).toCompleted.map t)) h
  have h4 := congrArg (q).map ((M).toCompleted.map_id (𝟙_ (DaggerKaroubi N.dagger)))
  have h5 := (q).map_id ((M).toCompleted.obj (𝟙_ (DaggerKaroubi N.dagger)))
  exact h2.symm.trans ((congrArg (q).map h1).symm.trans (h3.trans (h4.trans h5)))

set_option maxHeartbeats 2000000 in
/-- The image of the cut idempotent in the orbit cut is the cut idempotent there. -/
theorem cutIdemO_tensor :
    (q).map ((M).toCompleted.map (cutIdemK D N (a := a) ⊗ₘ cutIdemK D N (a := a))) =
      cutIdemO D N S (a := a) ⊗ₘ cutIdemO D N S (a := a) := by
  have h1 := CategoryTheory.Quotient.quotient_map_tensorHom (closedOrbitRel (J))
    ((M).toCompleted.map (cutIdemK D N (a := a))) ((M).toCompleted.map (cutIdemK D N (a := a)))
  have h2 := CStarNorm.toCompleted_tensorHom (D := DK) (M) (T := cutOCSquareProjectionTensor D N)
    (cutIdemK D N (a := a)) (cutIdemK D N (a := a))
  exact (congrArg (q).map h2).symm.trans h1.symm

/-- The cut square in the orbit cut followed by its inverse is the tensor square of the cut
    idempotent. -/
theorem cutSquareO_comp_inv :
    cutSquareO D N S εQ.hom.f ≫ cutSquareInvO D N S εQ.inv.f = cutIdemO D N S (a := a) ⊗ₘ cutIdemO D N S (a := a) := by
  have h := cornerSquare_comp_cutSquareInvK D N ha εQ
  have h1 := (M).toCompleted.map_comp (cornerSquare (DC) (N.toCompleted.map εQ.hom.f)) (cutSquareInvK D N εQ.inv.f)
  have h2 := (q).map_comp ((M).toCompleted.map (cornerSquare (DC) (N.toCompleted.map εQ.hom.f)))
    ((M).toCompleted.map (cutSquareInvK D N εQ.inv.f))
  have h3 := congrArg (fun t => (q).map ((M).toCompleted.map t)) h
  exact h2.symm.trans ((congrArg (q).map h1).symm.trans (h3.trans (cutIdemO_tensor D N S)))

/-- The half-braiding of the cut object satisfies the centre condition for its square. -/
theorem cutObjectO_centre {e : Z ⊗ Z ⟶ 𝟙_ C} (hε : CentreCondition b e) :
    CentreCondition (cutObjectHalfBraidingO D N S b) (cutSquareO D N S e) := by
  have hK := cornerHalfBraiding_centre (DC) (N.completedHalfBraiding b) (N.completedHalfBraiding_centre hε)
  have hM := CStarNorm.completedHalfBraiding_centre (D := DK) (M) (T := cutOCSquareProjectionTensor D N) hK
  have h := CategoryTheory.Quotient.quotientHalfBraiding_centre (closedOrbitRel (J)) hM
  exact h

set_option maxHeartbeats 2000000 in
/-- If the self-braiding of the summand is minus the idempotent square, the same holds for the cut
    object. -/
theorem cutObjectO_sign (sign : (a ⊗ₘ a) ≫ (b.β Z).hom = -(a ⊗ₘ a)) :
    (cutIdemO D N S (a := a) ⊗ₘ cutIdemO D N S (a := a)) ≫
        ((cutObjectHalfBraidingO D N S b).β (cutObjectO D N S Z)).hom =
      -(cutIdemO D N S (a := a) ⊗ₘ cutIdemO D N S (a := a)) := by
  have csign : (N.toCompleted.map a ⊗ₘ N.toCompleted.map a) ≫ ((N.completedHalfBraiding b).β Z).hom =
      -(N.toCompleted.map a ⊗ₘ N.toCompleted.map a) := by
    rw [N.toCompleted_tensorHom]
    change N.toCompleted.map (a ⊗ₘ a) ≫ N.toCompleted.map (b.β Z).hom = _
    rw [← CategoryTheory.Functor.map_comp, sign, CategoryTheory.Functor.map_neg]
    rfl
  have hK := cornerHalfBraiding_sign (DC) (N.completedHalfBraiding b) csign
  have hM := ((M).toCompleted.map_comp _ _).symm.trans ((congrArg (M).toCompleted.map hK).trans
    (M).toCompleted.map_neg)
  have hO := ((q).map_comp _ _).symm.trans ((congrArg (q).map hM).trans (q).map_neg)
  rw [← cutIdemO_tensor D N S]
  exact hO


/-- **The centre square of the image of the summand** along the normalized comparison, an isomorphism. -/
def cutCentreSquare {h : (q).obj (cutSummandL D N ha) ⟶ (q).obj (cutSummandL D N ha)}
    (hiso : (h ≫ cutCompO D N S ha) ≫ (Dq).adjoint (h ≫ cutCompO D N S ha) = 𝟙 _)
    (hinv : (cutCompO D N S ha ≫ (Dq).adjoint (cutCompO D N S ha)) ≫ (Dq).adjoint h ≫ h = 𝟙 _) :
    trivialCorner (Dq) ((q).obj (cutSummandL D N ha)) ⊗ trivialCorner (Dq) ((q).obj (cutSummandL D N ha)) ≅
      𝟙_ (OC) :=
  isometricSummandSquareIso (Dq) (P := trivialCorner (Dq) ((q).obj (cutSummandL D N ha))) (h ≫ cutCompO D N S ha)
    (Category.id_comp _) hiso (cutNormalized_idem D N S ha) (cutNormalized_range D N S ha hinv)
    (cutSquareInvO_comp D N S ha εQ) (cutSquareO_comp_inv D N S ha εQ)

set_option maxHeartbeats 1000000 in
/-- **The centre square satisfies the centre condition** for the normalized half-braiding. -/
theorem cutCentreSquare_centre (hε : CentreCondition b εQ.hom.f)
    {h : (q).obj (cutSummandL D N ha) ⟶ (q).obj (cutSummandL D N ha)}
    (hiso : (h ≫ cutCompO D N S ha) ≫ (Dq).adjoint (h ≫ cutCompO D N S ha) = 𝟙 _)
    (hinv : (cutCompO D N S ha ≫ (Dq).adjoint (cutCompO D N S ha)) ≫ (Dq).adjoint h ≫ h = 𝟙 _) :
    CentreCondition (cutSummandHalfBraidingC D N S ha hbu hac hiso hinv) (cutCentreSquare D N S ha εQ hiso hinv).hom :=
  isometricSummandHalfBraiding_centre (Dq) (cutObjectHalfBraidingO_unitary D N S hbu) (cutIdemO_central D N S hac)
    (P := trivialCorner (Dq) ((q).obj (cutSummandL D N ha))) (h ≫ cutCompO D N S ha) (Category.id_comp _) hiso
    (cutNormalized_idem D N S ha) (cutNormalized_range D N S ha hinv) (cutObjectO_centre D N S hε)

set_option maxHeartbeats 1000000 in
/-- **The self-passage of the normalized half-braiding is `-1`** when `a ⊗ a` has self-passage `-1`. -/
theorem cutSummandHalfBraidingC_self (sign : (a ⊗ₘ a) ≫ (b.β Z).hom = -(a ⊗ₘ a))
    {h : (q).obj (cutSummandL D N ha) ⟶ (q).obj (cutSummandL D N ha)}
    (hiso : (h ≫ cutCompO D N S ha) ≫ (Dq).adjoint (h ≫ cutCompO D N S ha) = 𝟙 _)
    (hinv : (cutCompO D N S ha ≫ (Dq).adjoint (cutCompO D N S ha)) ≫ (Dq).adjoint h ≫ h = 𝟙 _) :
    ((cutSummandHalfBraidingC D N S ha hbu hac hiso hinv).β (trivialCorner (Dq) ((q).obj (cutSummandL D N ha)))).hom =
      -𝟙 _ :=
  isometricSummandHalfBraiding_self (Dq) _ _ _ _ _ _ _ (cutObjectO_sign D N S sign)

set_option maxHeartbeats 2000000 in
/-- **A fermion half-braiding of the image of the summand for a unitary centre square** (Lemma 17.16):
the norm of the centre square is a transparent endomorphism of the unit, a positive scalar when the transparent
endomorphisms of the unit are scalars (`hTZ`), so a scalar multiple of the centre square is unitary, and the
normalized half-braiding is a fermion half-braiding for it. -/
theorem exists_cutSummandFermionBraiding
    (squares : ∀ {W X : (M).Completed} (f : W ⟶ X), ∃ g : W ⟶ W, f ≫ (M).dagger.adjoint f = g ≫ (M).dagger.adjoint g)
    (hTZ : ∀ v : 𝟙_ (OC) ⟶ 𝟙_ (OC), (∀ X : OC, (λ_ X).inv ≫ (v ▷ X) ≫ (λ_ X).hom =
      (ρ_ X).inv ≫ (X ◁ v) ≫ (ρ_ X).hom) → ∃ c : ℂ, v = c • 𝟙 (𝟙_ (OC)))
    (sign : (a ⊗ₘ a) ≫ (b.β Z).hom = -(a ⊗ₘ a)) (hε : CentreCondition b εQ.hom.f)
    {h : (q).obj (cutSummandL D N ha) ⟶ (q).obj (cutSummandL D N ha)}
    (hiso : (h ≫ cutCompO D N S ha) ≫ (Dq).adjoint (h ≫ cutCompO D N S ha) = 𝟙 _)
    (hinv : (cutCompO D N S ha ≫ (Dq).adjoint (cutCompO D N S ha)) ≫ (Dq).adjoint h ≫ h = 𝟙 _) :
    ∃ ε : trivialCorner (Dq) ((q).obj (cutSummandL D N ha)) ⊗ trivialCorner (Dq) ((q).obj (cutSummandL D N ha)) ≅
        𝟙_ (OC), (DOC).adjoint ε.hom = ε.inv ∧ ∃ B : FermionBraiding (DOC) _ ε,
      B.toHalfBraiding = cutSummandHalfBraidingC D N S ha hbu hac hiso hinv := by
  have hc := cutCentreSquare_centre D N S ha hbu hac εQ hε hiso hinv
  have hu := cutSummandHalfBraidingC_unitary D N S ha hbu hac hiso hinv
  have hs := cutSummandHalfBraidingC_self D N S ha hbu hac sign hiso hinv
  have h1 := orbitCut_unit_ne_zero S
  have key := exists_unitary_centre_square (DOC) (orbitRosterPointed S squares) h1 hTZ _ hu hs _ hc
  exact key

end SymPlGH.Evaluation.Symmetric
