module

public import SymPlGH.Evaluation.Symmetric.OrbitLabelTensor
public import SymPlGH.Evaluation.Symmetric.LabelLength
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
/-!
# The roster labels of the pointed cut category of a selected orbit

See Lemma 17.16.

The pointed labels of the pointed cut category of a selected orbit, indexed by an enumeration of the
arrow roster of its cut groupoid (`orbitRosterLabels`): the label of an index is the cut of the
representative of the enumerated arrow (`orbitRosterLabels_obj`). There are at most `|A|³` of them
(`card_orbitRosterLabels_le`), and a tensor product of two of them has length at most one
(`orbitRosterLabels_len_tensor_le`). The length of an object is at most the dimension of any additive
fibre that is nonzero on the cut of every arrow of the roster (`orbitRosterLabels_len_le_finrank`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : ComplexDagger C} (N : CStarNorm d) [T : N.TensorContractive]

/-- The monoidal structure on `N.Completed`. -/
noncomputable local instance orlCompletedMonoidal : MonoidalCategory N.Completed :=
  N.monoidalCompleted T
/-- The tensor product on `N.Completed` is additive in each variable. -/
local instance orlCompletedPreadditive : MonoidalPreadditive N.Completed :=
  N.monoidal_completed_preadditive
/-- The tensor product on `N.Completed` is `ℂ`-linear in each variable. -/
local instance orlCompletedLinear : MonoidalLinear ℂ N.Completed := N.monoidal_completed_linear

variable (D : MonoidalDagger N.Completed) (dagger : D.toComplexDagger = N.dagger)
  {A : Type*} [Group A] [Finite A] (L : A → N.Completed) (labelInverse : ∀ a, TensorInverse (L a))
  (unitIso : L 1 ≅ 𝟙_ N.Completed) (tensorIso : ∀ a b, L a ⊗ L b ≅ L (a * b))
  (y : completedUnitSpectrum N) [resolve : HasFiniteLabelResolutions N L]

local notation "J" => completedOrbitIdeal N D dagger L labelInverse unitIso tensorIso y
local notation "O" => CategoryTheory.Quotient (closedOrbitRel (J))
local notation "Dq" => completedOrbitMonoidalDagger N D dagger L labelInverse unitIso tensorIso y
local notation "Lq" => completedOrbitCutLabels N D dagger L labelInverse unitIso tensorIso y
local notation "chart" => completedOrbitUnitPointChart N D dagger L labelInverse unitIso tensorIso y
local notation "action" => completedUnitAction N D dagger L labelInverse unitIso tensorIso

/-- `closedOrbitRel (J)` is a congruence on morphisms. -/
local instance orlCongruence : Congruence (closedOrbitRel (J)) :=
  completedOrbitCongruence N D dagger L labelInverse unitIso tensorIso y
/-- The monoidal structure on `O`. -/
local instance orlMonoidal : MonoidalCategory (O) :=
  completedOrbitMonoidal N D dagger L labelInverse unitIso tensorIso y
/-- The tensor product on `O` is additive in each variable. -/
local instance orlPreadditive : MonoidalPreadditive (O) :=
  completed_orbit_monoidal_preadditive N D dagger L labelInverse unitIso tensorIso y
/-- The tensor product on `O` is `ℂ`-linear in each variable. -/
local instance orlLinear : MonoidalLinear ℂ (O) :=
  completed_orbit_monoidal_linear N D dagger L labelInverse unitIso tensorIso y
/-- The monoidal structure on `Karoubi (O)`. -/
local instance orlKaroubiMonoidal : MonoidalCategory (Karoubi (O)) := IdempotentCompletion.monoidal
/-- `Karoubi (O)` is a `ℂ`-linear category. -/
local instance orlKaroubiLinear : Linear ℂ (Karoubi (O)) := karoubiLinear ℂ
/-- The tensor product on `Karoubi (O)` is additive in each variable. -/
local instance orlKaroubiPreadditive : MonoidalPreadditive (Karoubi (O)) := karoubi_monoidal_preadditive
/-- The tensor product on `Karoubi (O)` is `ℂ`-linear in each variable. -/
local instance orlKaroubiMonoidalLinear : MonoidalLinear ℂ (Karoubi (O)) := karoubi_monoidal_linear
/-- The property `projectionProperty (Dq).toComplexDagger` contains the unit and is closed under
    the tensor product. -/
local instance orlProjectionMonoidal : (projectionProperty (Dq).toComplexDagger).IsMonoidal :=
  DaggerKaroubi.projection_monoidal (Dq)

/-- The arrow roster of the selected orbit, as a type with an action of the label group. -/
abbrev orbitRoster : Type _ :=
  letI := (action)
  (Lq).ArrowRoster (chart)

/-- `orbitRoster N D dagger L labelInverse unitIso tensorIso y` is finite. -/
instance orbitRoster_finite : Finite (orbitRoster N D dagger L labelInverse unitIso tensorIso y) :=
  completedOrbitCutRoster_finite N D dagger L labelInverse unitIso tensorIso y

end SymPlGH.Evaluation.Symmetric
