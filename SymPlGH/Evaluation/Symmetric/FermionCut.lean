module

public import SymPlGH.Evaluation.Symmetric.OrbitCutFibre
public import SymPlGH.Evaluation.Symmetric.FermionTransport

/-!
# A point-free object moves every roster cut

See Lemma 17.16: `f` is not isomorphic to `1_y`, and `f ⊗ a' != a'`.
Let `S` be a selected orbit of a completed palette and `F` an object of its orbit quotient with no nonzero arrow
`𝟙 → F`. Then `F`, as an object of the pointed cut category (`orbitCutObj`), moves every roster cut: no roster cut
`a` is isomorphic to `a ⊗ F` (`orbitRoster_not_shift`). The cut `a` is a corner of an invertible label, and an
inverse `a → a ⊗ F` of such an isomorphism is an arrow out of an invertible object into its translate by `F`, which
is zero (`eq_zero_of_pointFree`); so the identity of `a` would vanish.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger

universe u

variable {C : Type u} [Category.{0} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {d : ComplexDagger C} {N : CStarNorm d} [T : N.TensorContractive]
  {Ab : Type} [Group Ab] (S : CompletedOrbitSelection N Ab)

/-- The monoidal structure on `N.Completed`. -/
local instance fermionCutCompletedMonoidal : MonoidalCategory N.Completed := N.monoidalCompleted T
/-- The tensor product on `N.Completed` is additive in each variable. -/
local instance fermionCutCompletedPreadditive : MonoidalPreadditive N.Completed := N.monoidal_completed_preadditive
/-- The tensor product on `N.Completed` is `ℂ`-linear in each variable. -/
local instance fermionCutCompletedLinear : MonoidalLinear ℂ N.Completed := N.monoidal_completed_linear
/-- The identity of every object of the completion of `N` splits as a finite sum through the labels
    `S.labels.obj`. -/
local instance fermionCutResolves : HasFiniteLabelResolutions N S.labels.obj := S.resolves

local notation "J" => completedOrbitIdeal N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "O" => CategoryTheory.Quotient (closedOrbitRel (J))
local notation "Dq" => completedOrbitMonoidalDagger N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "act" => completedUnitAction N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso
local notation "chart" => completedOrbitUnitPointChart N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "Lq" => completedOrbitCutLabels N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "OC" => OrbitCut N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
  S.labels.tensorIso S.point

/-- `closedOrbitRel (J)` is a congruence on morphisms. -/
local instance fermionCutCongruence : Congruence (closedOrbitRel (J)) :=
  completedOrbitCongruence N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The monoidal structure on `O`. -/
local instance fermionCutMonoidal : MonoidalCategory (O) :=
  completedOrbitMonoidal N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The tensor product on `O` is additive in each variable. -/
local instance fermionCutPreadditive : MonoidalPreadditive (O) :=
  completed_orbit_monoidal_preadditive N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The tensor product on `O` is `ℂ`-linear in each variable. -/
local instance fermionCutLinear : MonoidalLinear ℂ (O) :=
  completed_orbit_monoidal_linear N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The monoidal structure on `Karoubi (O)`. -/
local instance fermionCutKaroubiMonoidal : MonoidalCategory (Karoubi (O)) := IdempotentCompletion.monoidal
/-- `Karoubi (O)` is a `ℂ`-linear category. -/
local instance fermionCutKaroubiLinear : Linear ℂ (Karoubi (O)) := karoubiLinear ℂ
/-- The tensor product on `Karoubi (O)` is additive in each variable. -/
local instance fermionCutKaroubiPreadditive : MonoidalPreadditive (Karoubi (O)) := karoubi_monoidal_preadditive
/-- The tensor product on `Karoubi (O)` is `ℂ`-linear in each variable. -/
local instance fermionCutKaroubiMonoidalLinear : MonoidalLinear ℂ (Karoubi (O)) := karoubi_monoidal_linear
/-- The property `projectionProperty (Dq).toComplexDagger` contains the unit and is closed under
    the tensor product. -/
local instance fermionCutProjectionMonoidal : (projectionProperty (Dq).toComplexDagger).IsMonoidal :=
  DaggerKaroubi.projection_monoidal (Dq)

/-- **An object of the orbit quotient in the pointed cut category**, with the identity projection. -/
def orbitCutObj (F : O) : OC :=
  ⟨(toKaroubi (O)).obj F, (Dq).toComplexDagger.adjoint_id F⟩

/-- The underlying object of a roster cut is the label of its representative arrow, which is invertible. -/
def orbitRosterInverse
    (squares : ∀ {W X : N.Completed} (f : W ⟶ X), ∃ g : W ⟶ W, f ≫ N.dagger.adjoint f = g ≫ N.dagger.adjoint g)
    (r : OrbitRoster S) : TensorInverse ((orbitRosterPointed S squares).obj r).obj.X :=
  letI := S.finiteLabels
  letI := (act)
  (Lq).inverse ((Lq).representative (chart) r.2.2).label

/-- **A point-free object of the orbit quotient moves every roster cut** (Lemma 17.16). -/
theorem orbitRoster_not_shift
    (squares : ∀ {W X : N.Completed} (f : W ⟶ X), ∃ g : W ⟶ W, f ≫ N.dagger.adjoint f = g ≫ N.dagger.adjoint g)
    {F : O} (hF : ∀ g : 𝟙_ (O) ⟶ F, g = 0) (r : OrbitRoster S)
    (i : (orbitRosterPointed S squares).obj r ⊗ orbitCutObj S F ≅ (orbitRosterPointed S squares).obj r) : False := by
  apply (orbitRosterPointed S squares).id_ne r
  have z : DaggerKaroubi.underlying (Dq).toComplexDagger i.inv = 0 :=
    eq_zero_of_pointFree (orbitRosterInverse S squares r) hF (DaggerKaroubi.underlying (Dq).toComplexDagger i.inv)
  rw [← i.inv_hom_id]
  apply DaggerKaroubi.underlying_injective (Dq).toComplexDagger
  change DaggerKaroubi.underlying (Dq).toComplexDagger i.inv ≫ DaggerKaroubi.underlying (Dq).toComplexDagger i.hom =
    DaggerKaroubi.underlying (Dq).toComplexDagger (0 : (orbitRosterPointed S squares).obj r ⟶ _)
  rw [z, Limits.zero_comp]
  rfl

end SymPlGH.Evaluation.Symmetric
