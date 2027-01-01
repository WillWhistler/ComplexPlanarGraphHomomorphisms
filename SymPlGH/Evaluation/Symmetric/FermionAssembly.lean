module

public import SymPlGH.Evaluation.Symmetric.FermionCut
public import SymPlGH.Evaluation.Symmetric.FermionProjection
public import SymPlGH.Evaluation.Symmetric.ReadingOrbit
public import SymPlGH.Evaluation.Symmetric.LabelShift
public import SymPlGH.Evaluation.Symmetric.OrbitCutFermion

/-!
# The fermion at the pointed cut category

See Lemma 17.16 (`f` moves every label; a unitary `epsilon : f ⊗ f → 1` with `epsilon ⊗ I_f = I_f ⊗ epsilon`) and
Section 17. Let a
summand `⟨Z, p⟩` of a monoidal C⋆ opening have no nonzero arrow from the unit (`u ≫ p = 0` for every `u : 𝟙 → Z`),
let the two actions of the endomorphisms of the unit agree on `Z`, and let its image `L` in the completed
projection palette carry an isomorphism `ε₀ : L ⊗ L ≅ 𝟙` with `ε₀ ⊗ I_L = I_L ⊗ ε₀`. Then for every selected orbit
`S` of the completed projection palette, the image `f` of `L` in the pointed cut category of `S` carries a unitary
`ε : f ⊗ f ≅ 𝟙` with `ε ⊗ I_f = I_f ⊗ ε`, and `f` moves every roster cut (`exists_cutFermion`). The square is made
unitary in the completed projection palette by an endomorphism `g` of the unit with `ε₀^{-1} (ε₀^{-1})^† = g g^†`
(the positive squares of the palette), the two actions of `g` on `L` agreeing; it is carried to the cut by the
dagger tensor functor of the orbit projection. The image of `L` in the orbit quotient has no nonzero arrow from the
unit, so it moves every roster cut (`orbitRoster_not_shift`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger UniformSpace

section Transport

variable {Q₁ Q₂ : Type*} [Category Q₁] [Preadditive Q₁] [Linear ℂ Q₁] [MonoidalCategory Q₁]
  [Category Q₂] [Preadditive Q₂] [Linear ℂ Q₂] [MonoidalCategory Q₂]
  {d₁ : MonoidalDagger Q₁} {d₂ : MonoidalDagger Q₂} {Φ : Q₁ ⥤ Q₂} [Φ.Monoidal]

/-- **A dagger tensor functor carries a unitary square to a unitary square.** -/
theorem DaggerTensorFunctor.square_unitary (h : DaggerTensorFunctor d₁ d₂ Φ) {f : Q₁} (ε : f ⊗ f ≅ 𝟙_ Q₁)
    (hε : d₁.adjoint ε.hom = ε.inv) :
    d₂.adjoint (Functor.Monoidal.μIso Φ f f ≪≫ Φ.mapIso ε ≪≫ (Functor.Monoidal.εIso Φ).symm).hom =
      (Functor.Monoidal.μIso Φ f f ≪≫ Φ.mapIso ε ≪≫ (Functor.Monoidal.εIso Φ).symm).inv := by
  have hε' : d₂.adjoint (Functor.Monoidal.εIso Φ).inv = (Functor.Monoidal.εIso Φ).hom := by
    rw [← h.ε_unitary, d₂.adjoint_adjoint]
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Functor.mapIso_hom, Functor.mapIso_inv,
    d₂.adjoint_comp, hε', ← h.map_adjoint, hε, h.μ_unitary, Category.assoc]

end Transport

universe u

variable {C : Type u} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  (D : MonoidalDagger C) (N : CStarNorm D.toComplexDagger) [T : N.TensorContractive]

/-- The monoidal structure on `N.Completed`. -/
local instance fermionAsmCompletedMonoidal : MonoidalCategory N.Completed := N.monoidalCompleted T
/-- The tensor product on `N.Completed` is additive in each variable. -/
local instance fermionAsmCompletedPreadditive : MonoidalPreadditive N.Completed := N.monoidal_completed_preadditive
/-- The tensor product on `N.Completed` is `ℂ`-linear in each variable. -/
local instance fermionAsmCompletedLinear : MonoidalLinear ℂ N.Completed := N.monoidal_completed_linear
/-- `Karoubi N.Completed` is a `ℂ`-linear category. -/
local instance fermionAsmKaroubiLinear : Linear ℂ (Karoubi N.Completed) := karoubiLinear ℂ
/-- The monoidal structure on `Karoubi N.Completed`. -/
local instance fermionAsmKaroubiMonoidal : MonoidalCategory (Karoubi N.Completed) := IdempotentCompletion.monoidal
/-- The tensor product on `Karoubi N.Completed` is additive in each variable. -/
local instance fermionAsmKaroubiPreadditive : MonoidalPreadditive (Karoubi N.Completed) :=
  karoubi_monoidal_preadditive
/-- The tensor product on `Karoubi N.Completed` is `ℂ`-linear in each variable. -/
local instance fermionAsmKaroubiMonoidalLinear : MonoidalLinear ℂ (Karoubi N.Completed) := karoubi_monoidal_linear
/-- `Karoubi C` is a `ℂ`-linear category. -/
local instance fermionAsmSourceLinear : Linear ℂ (Karoubi C) := karoubiLinear ℂ
/-- The monoidal structure on `Karoubi C`. -/
local instance fermionAsmSourceMonoidal : MonoidalCategory (Karoubi C) := IdempotentCompletion.monoidal

local notation "DC" => CStarNorm.monoidalDaggerCompleted D N T

/-- The property `projectionProperty N.dagger` contains the unit and is closed under the tensor
    product. -/
local instance fermionAsmProjectionMonoidal : (projectionProperty N.dagger).IsMonoidal :=
  DaggerKaroubi.projection_monoidal (DC)

local notation "M" => completedProjectionNorm N

/-- The tensor product on `M` does not increase norms. -/
local instance fermionAsmProjectionTensor : (M).TensorContractive := completedProjectionNorm_tensorContractive D N
/-- The monoidal structure on `(M).Completed`. -/
local instance fermionAsmProjectionCompletedMonoidal : MonoidalCategory (M).Completed :=
  (M).monoidalCompleted (fermionAsmProjectionTensor D N)
/-- The tensor product on `(M).Completed` is additive in each variable. -/
local instance fermionAsmProjectionCompletedPreadditive : MonoidalPreadditive (M).Completed :=
  (M).monoidal_completed_preadditive
/-- The tensor product on `(M).Completed` is `ℂ`-linear in each variable. -/
local instance fermionAsmProjectionCompletedLinear : MonoidalLinear ℂ (M).Completed :=
  (M).monoidal_completed_linear

local notation "F" => completedProjectionFunctor D N

variable {Ab : Type} [Group Ab] (S : CompletedOrbitSelection (completedProjectionNorm N) Ab)

/-- The identity of every object of the completion of `M` splits as a finite sum through the labels
    `S.labels.obj`. -/
local instance fermionAsmResolves : HasFiniteLabelResolutions (M) S.labels.obj := S.resolves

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
local instance fermionAsmCongruence : Congruence (closedOrbitRel (J)) :=
  completedOrbitCongruence (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The monoidal structure on `O`. -/
local instance fermionAsmMonoidal : MonoidalCategory (O) :=
  completedOrbitMonoidal (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The tensor product on `O` is additive in each variable. -/
local instance fermionAsmPreadditive : MonoidalPreadditive (O) :=
  completed_orbit_monoidal_preadditive (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The tensor product on `O` is `ℂ`-linear in each variable. -/
local instance fermionAsmLinear : MonoidalLinear ℂ (O) :=
  completed_orbit_monoidal_linear (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- `q` is a monoidal functor. -/
local instance fermionAsmProjection : (q).Monoidal :=
  completedOrbitProjectionMonoidal (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The monoidal structure on `Karoubi (O)`. -/
local instance fermionAsmOKaroubiMonoidal : MonoidalCategory (Karoubi (O)) := IdempotentCompletion.monoidal
/-- `Karoubi (O)` is a `ℂ`-linear category. -/
local instance fermionAsmOKaroubiLinear : Linear ℂ (Karoubi (O)) := karoubiLinear ℂ
/-- The tensor product on `Karoubi (O)` is additive in each variable. -/
local instance fermionAsmOKaroubiPreadditive : MonoidalPreadditive (Karoubi (O)) := karoubi_monoidal_preadditive
/-- The tensor product on `Karoubi (O)` is `ℂ`-linear in each variable. -/
local instance fermionAsmOKaroubiMonoidalLinear : MonoidalLinear ℂ (Karoubi (O)) := karoubi_monoidal_linear
/-- The property `projectionProperty (Dq).toComplexDagger` contains the unit and is closed under
    the tensor product. -/
local instance fermionAsmCutProjectionMonoidal : (projectionProperty (Dq).toComplexDagger).IsMonoidal :=
  DaggerKaroubi.projection_monoidal (Dq)
/-- `projectionIncl (Dq)` is a monoidal functor. -/
local instance fermionAsmCutIncl : (projectionIncl (Dq)).Monoidal := projectionInclMonoidal (Dq)

end SymPlGH.Evaluation.Symmetric
