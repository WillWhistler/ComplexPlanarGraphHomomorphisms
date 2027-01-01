module

public import SymPlGH.Evaluation.Symmetric.FermionCutBraiding
public import SymPlGH.Evaluation.Symmetric.FermionCutSquareOC
public import SymPlGH.Evaluation.Symmetric.CutFermionSquare

/-!
# The fermion half-braiding at a fermion of the pointed cut category

See Lemma 17.16 (the fermion `f`, its half-braiding `c_(f,-)` and a unitary square `epsilon`, a centre
morphism). An isomorphism out of a
scalar-simple object is unitary up to a nonzero real scalar when the positive squares have square roots
(`exists_adjoint_eq_smul_inv`); over a scalar-simple completed unit the unit of the pointed cut category is
scalar-simple (`orbitCut_unit_scalarSimple`). A fermion half-braiding for a square makes the square contract
(`FermionBraiding.contracts`), so a fermion of the pointed cut category with its square replaced by another unitary
square that contracts is again a fermion (`CutFermion.withSquare`): the labels moved by the fermion do not depend on
the square. When the fermion is the image of an object isomorphic to the image of a central summand, the comparison is
normalized to a unitary at the pointed cut category, and the fermion with the unitary centre square of the summand
carried along it carries the normalized half-braiding of the summand (`exists_cutFermionBraiding`).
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
local instance cutConjCompletedMonoidal : MonoidalCategory N.Completed := N.monoidalCompleted T
/-- The tensor product on `N.Completed` is additive in each variable. -/
local instance cutConjCompletedPreadditive : MonoidalPreadditive N.Completed := N.monoidal_completed_preadditive
/-- The tensor product on `N.Completed` is `ℂ`-linear in each variable. -/
local instance cutConjCompletedLinear : MonoidalLinear ℂ N.Completed := N.monoidal_completed_linear
/-- `Karoubi N.Completed` is a `ℂ`-linear category. -/
local instance cutConjKaroubiLinear : Linear ℂ (Karoubi N.Completed) := karoubiLinear ℂ
/-- The monoidal structure on `Karoubi N.Completed`. -/
local instance cutConjKaroubiMonoidal : MonoidalCategory (Karoubi N.Completed) := IdempotentCompletion.monoidal
/-- The tensor product on `Karoubi N.Completed` is additive in each variable. -/
local instance cutConjKaroubiPreadditive : MonoidalPreadditive (Karoubi N.Completed) :=
  karoubi_monoidal_preadditive
/-- The tensor product on `Karoubi N.Completed` is `ℂ`-linear in each variable. -/
local instance cutConjKaroubiMonoidalLinear : MonoidalLinear ℂ (Karoubi N.Completed) := karoubi_monoidal_linear

local notation "DC" => CStarNorm.monoidalDaggerCompleted D N T

/-- The property `projectionProperty N.dagger` contains the unit and is closed under the tensor
    product. -/
local instance cutConjProjectionMonoidal : (projectionProperty N.dagger).IsMonoidal :=
  DaggerKaroubi.projection_monoidal (DC)

local notation "M" => completedProjectionNorm N
local notation "DK" => DaggerKaroubi.monoidalDagger (DC)

/-- The tensor product on `M` does not increase norms. -/
local instance cutConjProjectionTensor : (M).TensorContractive := completedProjectionNorm_tensorContractive D N
/-- The monoidal structure on `(M).Completed`. -/
local instance cutConjProjectionCompletedMonoidal : MonoidalCategory (M).Completed :=
  (M).monoidalCompleted (cutConjProjectionTensor D N)
/-- The tensor product on `(M).Completed` is additive in each variable. -/
local instance cutConjProjectionCompletedPreadditive : MonoidalPreadditive (M).Completed :=
  (M).monoidal_completed_preadditive
/-- The tensor product on `(M).Completed` is `ℂ`-linear in each variable. -/
local instance cutConjProjectionCompletedLinear : MonoidalLinear ℂ (M).Completed :=
  (M).monoidal_completed_linear

variable {Ab : Type} [Group Ab] (S : CompletedOrbitSelection (completedProjectionNorm N) Ab)

/-- The identity of every object of the completion of `M` splits as a finite sum through the labels
    `S.labels.obj`. -/
local instance cutConjResolves : HasFiniteLabelResolutions (M) S.labels.obj := S.resolves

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
local instance cutConjCongruence : Congruence (closedOrbitRel (J)) :=
  completedOrbitCongruence (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The relation `closedOrbitRel (J)` is stable under whiskering. -/
local instance cutConjStable : CategoryTheory.Quotient.WhiskerStable (closedOrbitRel (J)) :=
  completed_orbit_whisker_stable (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point S.resolves
/-- The monoidal structure on `O`. -/
local instance cutConjMonoidal : MonoidalCategory (O) :=
  completedOrbitMonoidal (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The tensor product on `O` is additive in each variable. -/
local instance cutConjPreadditive : MonoidalPreadditive (O) :=
  completed_orbit_monoidal_preadditive (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The tensor product on `O` is `ℂ`-linear in each variable. -/
local instance cutConjLinear : MonoidalLinear ℂ (O) :=
  completed_orbit_monoidal_linear (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The monoidal structure on `Karoubi (O)`. -/
local instance cutConjOKaroubiMonoidal : MonoidalCategory (Karoubi (O)) := IdempotentCompletion.monoidal
/-- `Karoubi (O)` is a `ℂ`-linear category. -/
local instance cutConjOKaroubiLinear : Linear ℂ (Karoubi (O)) := karoubiLinear ℂ
/-- The tensor product on `Karoubi (O)` is additive in each variable. -/
local instance cutConjOKaroubiPreadditive : MonoidalPreadditive (Karoubi (O)) := karoubi_monoidal_preadditive
/-- The tensor product on `Karoubi (O)` is `ℂ`-linear in each variable. -/
local instance cutConjOKaroubiMonoidalLinear : MonoidalLinear ℂ (Karoubi (O)) := karoubi_monoidal_linear
/-- The property `projectionProperty (Dq).toComplexDagger` contains the unit and is closed under
    the tensor product. -/
local instance cutConjCutProjectionMonoidal : (projectionProperty (Dq).toComplexDagger).IsMonoidal :=
  DaggerKaroubi.projection_monoidal (Dq)

/-- `Karoubi C` is a `ℂ`-linear category. -/
local instance cutConjSourceLinear : Linear ℂ (Karoubi C) := karoubiLinear ℂ
/-- The monoidal structure on `Karoubi C`. -/
local instance cutConjSourceMonoidal : MonoidalCategory (Karoubi C) := IdempotentCompletion.monoidal

/-- `completedProjectionFunctor D N` is a monoidal functor. -/
local instance cutConjFMonoidal : (completedProjectionFunctor D N).Monoidal := completedProjectionFunctorMonoidal D N

section Generic

universe v' w'

variable {Q : Type w'} [Category.{v'} Q] [Preadditive Q] [Linear ℂ Q] (d : ComplexDagger Q)

/-- A rescaled unitary isomorphism composed with an identity isomorphism of an equality is still
    rescaled unitary with the same scalar. -/
theorem adjoint_trans_eqToIso {X Y Y' : Q} (ψ : X ≅ Y) (h : Y = Y') {r : ℂ} (hψ : d.adjoint ψ.hom = r • ψ.inv) :
    d.adjoint (ψ ≪≫ eqToIso h).hom = r • (ψ ≪≫ eqToIso h).inv := by
  subst h
  simpa using hψ

variable {Q₂ : Type*} [Category Q₂] [Preadditive Q₂] [Linear ℂ Q₂] [MonoidalCategory Q₂] [MonoidalCategory Q]
  {d₁ : MonoidalDagger Q} {d₂ : MonoidalDagger Q₂} {Φ : Q ⥤ Q₂} [Φ.Monoidal] [Φ.Linear ℂ]

/-- **The image of an isomorphism under a dagger tensor functor is a unitary after a normalization** (Lemma 17.16) when
the target resolves through labels and has a finite-dimensional endomorphism algebra at the source: the square of the
image is the image of a square, so an invertible endomorphism makes the image an isometry. -/
theorem exists_functor_unitary_of_iso (hΦ : DaggerTensorFunctor d₁ d₂ Φ)
    (squares : ∀ {W X : Q} (f : W ⟶ X), ∃ g : W ⟶ W, f ≫ d₁.adjoint f = g ≫ d₁.adjoint g)
    {Lab : Type} (P : PointedLabels d₂ Lab) {X Y : Q} [FiniteDimensional ℂ (Φ.obj X ⟶ Φ.obj X)] (ψ : X ≅ Y) :
    ∃ ψ' : Φ.obj X ≅ Φ.obj Y, d₂.adjoint ψ'.hom = ψ'.inv := by
  obtain ⟨k, hk0⟩ := squares ψ.hom
  have hk : Φ.map ψ.hom ≫ d₂.adjoint (Φ.map ψ.hom) = Φ.map k ≫ d₂.adjoint (Φ.map k) := by
    rw [← hΦ.map_adjoint, ← hΦ.map_adjoint, ← Φ.map_comp, ← Φ.map_comp, hk0]
  have huθ : Φ.map ψ.hom ≫ Φ.map ψ.inv = 𝟙 _ := by rw [← Φ.map_comp, ψ.hom_inv_id, Φ.map_id]
  have hθu : Φ.map ψ.inv ≫ Φ.map ψ.hom = 𝟙 _ := by rw [← Φ.map_comp, ψ.inv_hom_id, Φ.map_id]
  obtain ⟨g, hgk, hkg, hgu, -⟩ := P.exists_isometry_of_splitMono huθ hk
  have hi1 : (g ≫ Φ.map ψ.hom) ≫ (Φ.map ψ.inv ≫ Φ.map k) = 𝟙 _ := by
    rw [Category.assoc, reassoc_of% huθ, hgk]
  have hi2 : (Φ.map ψ.inv ≫ Φ.map k) ≫ (g ≫ Φ.map ψ.hom) = 𝟙 _ := by
    rw [Category.assoc, reassoc_of% hkg, hθu]
  refine ⟨⟨g ≫ Φ.map ψ.hom, Φ.map ψ.inv ≫ Φ.map k, hi1, hi2⟩, ?_⟩
  change d₂.adjoint (g ≫ Φ.map ψ.hom) = Φ.map ψ.inv ≫ Φ.map k
  calc d₂.adjoint (g ≫ Φ.map ψ.hom)
      = (Φ.map ψ.inv ≫ Φ.map k) ≫ (g ≫ Φ.map ψ.hom) ≫ d₂.adjoint (g ≫ Φ.map ψ.hom) := by
        rw [← Category.assoc, hi2, Category.id_comp]
    _ = Φ.map ψ.inv ≫ Φ.map k := by rw [hgu, Category.comp_id]

end Generic

variable {Z : C} {a : Z ⟶ Z} (ha : a ≫ a = a)
  {b : HalfBraiding Z} (hbu : ∀ U, D.adjoint (b.β U).hom = (b.β U).inv)
  (hac : ∀ U, (a ▷ U) ≫ (b.β U).hom = (b.β U).hom ≫ (U ◁ a))

set_option quotPrecheck false in
local notation "Qf" => (q) ⋙ projectionIncl (Dq)

/-- `projectionIncl (Dq)` is a monoidal functor. -/
local instance cutConjCutIncl : (projectionIncl (Dq)).Monoidal := projectionInclMonoidal (Dq)
/-- `q` is a monoidal functor. -/
local instance cutConjProjection : (q).Monoidal :=
  completedOrbitProjectionMonoidal (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point




set_option maxHeartbeats 6000000 in
include hbu hac in
/-- **The fermion half-braiding at the fermion of the pointed cut category** (Lemma 17.16): when the
fermion `cf` is the image of an object `fK` of the completed projection palette isomorphic to the image of a central
summand with a square satisfying the centre condition, and the transparent endomorphisms of the unit of the pointed
cut category are scalars, the comparison is normalized to a unitary `ψ` at the pointed cut category, and the fermion
`cf'` with the object of `cf` and the unitary centre square of the summand carried along `ψ` carries the normalized
half-braiding of the summand carried along `ψ`. -/
theorem exists_cutFermionBraiding
    (squares : ∀ {W X : (M).Completed} (f : W ⟶ X), ∃ g : W ⟶ W, f ≫ (M).dagger.adjoint f = g ≫ (M).dagger.adjoint g)
    (hTZ : ∀ v : 𝟙_ (OC) ⟶ 𝟙_ (OC), (∀ X : OC, (λ_ X).inv ≫ (v ▷ X) ≫ (λ_ X).hom =
      (ρ_ X).inv ≫ (X ◁ v) ≫ (ρ_ X).hom) → ∃ c : ℂ, v = c • 𝟙 (𝟙_ (OC)))
    (sign : (a ⊗ₘ a) ≫ (b.β Z).hom = -(a ⊗ₘ a))
    (εQ : (⟨Z, a, ha⟩ : Karoubi C) ⊗ ⟨Z, a, ha⟩ ≅ 𝟙_ (Karoubi C)) (hε : CentreCondition b εQ.hom.f)
    (cf : CutFermion S squares) {fK : (M).Completed} (hcf : cf.obj = (Qf).obj fK)
    (ψM : cutSummandL D N ha ≅ fK) :
    ∃ (h : (q).obj (cutSummandL D N ha) ⟶ (q).obj (cutSummandL D N ha))
      (hiso : (h ≫ cutCompO D N S ha) ≫ (Dq).adjoint (h ≫ cutCompO D N S ha) = 𝟙 _)
      (hinv : (cutCompO D N S ha ≫ (Dq).adjoint (cutCompO D N S ha)) ≫ (Dq).adjoint h ≫ h = 𝟙 _)
      (cf' : CutFermion S squares) (_ : cf'.obj = cf.obj)
      (ψ : trivialCorner (Dq) ((q).obj (cutSummandL D N ha)) ≅ cf'.obj) (_ : (DOC).adjoint ψ.hom = ψ.inv)
      (B : FermionBraiding (DOC) cf'.obj cf'.square),
      B.toHalfBraiding = halfBraidingOfIso (cutSummandHalfBraidingC D N S ha hbu hac hiso hinv) ψ := by
  refine (exists_cutNormalizer D N S ha squares).elim fun h hh => ?_
  refine hh.2.elim fun hiso hinv => ?_
  refine (exists_cutSummandFermionBraiding D N S ha hbu hac εQ squares hTZ sign hε hiso hinv).elim
    fun ε hεB => ?_
  refine hεB.2.elim fun B hB => ?_
  have hεu := hεB.1
  have hQ : DaggerTensorFunctor S.dagger (DOC) (Qf) :=
    (orbitProjection_daggerTensor S).comp (projectionIncl_daggerTensor (Dq))
  have sq : ∀ {W X : (M).Completed} (f : W ⟶ X), ∃ g : W ⟶ W, f ≫ S.dagger.adjoint f = g ≫ S.dagger.adjoint g := by
    intro W X f
    rw [S.dagger_eq]
    exact squares f
  have := S.finiteLabels
  have hfin := (orbitCut_pointedLabels (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point squares)
  refine hfin.2.elim fun Lab hLab => hLab.elim fun _ hLab => hLab.elim fun _ hPL => hPL.elim fun PL => ?_
  have : FiniteDimensional ℂ (((Qf).obj (cutSummandL D N ha)) ⟶ ((Qf).obj (cutSummandL D N ha))) := hfin.1 _ _
  refine (exists_functor_unitary_of_iso hQ sq PL ψM).elim fun ψ1 hψ1 => ?_
  let ψ : trivialCorner (Dq) ((q).obj (cutSummandL D N ha)) ≅ cf.obj := ψ1 ≪≫ eqToIso hcf.symm
  have hψ : (DOC).adjoint ψ.hom = ψ.inv := by
    have h1 := adjoint_trans_eqToIso (DOC).toComplexDagger ψ1 hcf.symm (r := 1) (by rw [one_smul]; exact hψ1)
    rwa [one_smul] at h1
  have hψi : (DOC).adjoint ψ.inv = ψ.hom := by rw [← hψ, (DOC).adjoint_adjoint]
  let ε' : cf.obj ⊗ cf.obj ≅ 𝟙_ (OC) := (ψ.symm ⊗ᵢ ψ.symm) ≪≫ ε
  have hε' : ε'.hom = (1 : ℂ) • ((ψ.inv ⊗ₘ ψ.inv) ≫ ε.hom) := by rw [one_smul]; rfl
  let B' := B.ofIso ψ one_ne_zero (by rw [map_one]) (by rw [one_smul]; exact hψ) ε' 1 hε'
  have hu' : (DOC).adjoint ε'.hom = ε'.inv := by
    change (DOC).adjoint ((ψ.inv ⊗ₘ ψ.inv) ≫ ε.hom) = ε.inv ≫ (ψ.hom ⊗ₘ ψ.hom)
    rw [(DOC).adjoint_comp, hεu, DaggerKaroubi.adjoint_tensor, hψi]
  refine ⟨h, hiso, hinv, cf.withFermionBraiding ε' hu' B', rfl, ψ, hψ, B', ?_⟩
  exact congrArg (fun t => halfBraidingOfIso t ψ) hB

include hbu hac in
/-- **The fermion half-braiding at the fermion of the pointed cut category** (Lemma 17.16): the fermion with the
object of `cf` and the unitary centre square of `exists_cutFermionBraiding` carries a fermion half-braiding. -/
theorem nonempty_cutFermionBraiding
    (squares : ∀ {W X : (M).Completed} (f : W ⟶ X), ∃ g : W ⟶ W, f ≫ (M).dagger.adjoint f = g ≫ (M).dagger.adjoint g)
    (hTZ : ∀ v : 𝟙_ (OC) ⟶ 𝟙_ (OC), (∀ X : OC, (λ_ X).inv ≫ (v ▷ X) ≫ (λ_ X).hom =
      (ρ_ X).inv ≫ (X ◁ v) ≫ (ρ_ X).hom) → ∃ c : ℂ, v = c • 𝟙 (𝟙_ (OC)))
    (sign : (a ⊗ₘ a) ≫ (b.β Z).hom = -(a ⊗ₘ a))
    (εQ : (⟨Z, a, ha⟩ : Karoubi C) ⊗ ⟨Z, a, ha⟩ ≅ 𝟙_ (Karoubi C)) (hε : CentreCondition b εQ.hom.f)
    (cf : CutFermion S squares) {fK : (M).Completed} (hcf : cf.obj = (Qf).obj fK)
    (ψM : cutSummandL D N ha ≅ fK) :
    ∃ cf' : CutFermion S squares, cf'.obj = cf.obj ∧ Nonempty (FermionBraiding (DOC) cf'.obj cf'.square) := by
  obtain ⟨_, _, _, cf', hobj, _, _, B, _⟩ :=
    exists_cutFermionBraiding D N S ha hbu hac squares hTZ sign εQ hε cf hcf ψM
  exact ⟨cf', hobj, ⟨B⟩⟩

end SymPlGH.Evaluation.Symmetric
