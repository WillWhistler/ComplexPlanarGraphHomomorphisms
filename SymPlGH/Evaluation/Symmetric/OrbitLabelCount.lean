module

public import SymPlGH.Evaluation.Symmetric.OrbitPointedLabels

/-!
# The number of labels of the pointed cut category of an orbit

See Lemma 17.16 (the pointed presentation of the selected orbit: a finite pointed groupoid presentation `C_2` of `C_1`
in which every closed value is preserved).

The arrows of the cut groupoid of a point chart are classes of labelled arrows between points, and a
labelled arrow is determined by its two points and its label, so the arrow roster has at most
`|P|² · |A|` elements (`PointCutLabels.card_arrowRoster_le`). For the selected orbit the points form
one orbit of the label group, so the pointed cut category has at most `|A|³` labels
(`card_orbitRoster_le`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.CompactOpening

open CategoryTheory

universe u v a p

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {A : Type a} [Group A] {P : Type p}

namespace PointCutLabels

variable (L : PointCutLabels C A) (chart : UnitPointChart (C := C) P)

end PointCutLabels

end SymPlGH.CompactOpening

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : ComplexDagger C} (N : CStarNorm d) [T : N.TensorContractive]

/-- The monoidal structure on `N.Completed`. -/
noncomputable local instance olcCompletedMonoidal : MonoidalCategory N.Completed :=
  N.monoidalCompleted T
/-- The tensor product on `N.Completed` is additive in each variable. -/
local instance olcCompletedPreadditive : MonoidalPreadditive N.Completed :=
  N.monoidal_completed_preadditive
/-- The tensor product on `N.Completed` is `ℂ`-linear in each variable. -/
local instance olcCompletedLinear : MonoidalLinear ℂ N.Completed := N.monoidal_completed_linear

variable (D : MonoidalDagger N.Completed) (dagger : D.toComplexDagger = N.dagger)
  {A : Type*} [Group A] [Finite A] (L : A → N.Completed) (labelInverse : ∀ a, TensorInverse (L a))
  (unitIso : L 1 ≅ 𝟙_ N.Completed) (tensorIso : ∀ a b, L a ⊗ L b ≅ L (a * b))
  (y : completedUnitSpectrum N) [resolve : HasFiniteLabelResolutions N L]

local notation "J" => completedOrbitIdeal N D dagger L labelInverse unitIso tensorIso y
local notation "O" => CategoryTheory.Quotient (closedOrbitRel (J))
local notation "Dq" => completedOrbitMonoidalDagger N D dagger L labelInverse unitIso tensorIso y

/-- `closedOrbitRel (J)` is a congruence on morphisms. -/
local instance olcCongruence : Congruence (closedOrbitRel (J)) :=
  completedOrbitCongruence N D dagger L labelInverse unitIso tensorIso y
/-- The monoidal structure on `O`. -/
local instance olcMonoidal : MonoidalCategory (O) :=
  completedOrbitMonoidal N D dagger L labelInverse unitIso tensorIso y
/-- The tensor product on `O` is additive in each variable. -/
local instance olcPreadditive : MonoidalPreadditive (O) :=
  completed_orbit_monoidal_preadditive N D dagger L labelInverse unitIso tensorIso y
/-- The tensor product on `O` is `ℂ`-linear in each variable. -/
local instance olcLinear : MonoidalLinear ℂ (O) :=
  completed_orbit_monoidal_linear N D dagger L labelInverse unitIso tensorIso y
/-- The monoidal structure on `Karoubi (O)`. -/
local instance olcKaroubiMonoidal : MonoidalCategory (Karoubi (O)) := IdempotentCompletion.monoidal
/-- `Karoubi (O)` is a `ℂ`-linear category. -/
local instance olcKaroubiLinear : Linear ℂ (Karoubi (O)) := karoubiLinear ℂ
/-- The tensor product on `Karoubi (O)` is additive in each variable. -/
local instance olcKaroubiPreadditive : MonoidalPreadditive (Karoubi (O)) := karoubi_monoidal_preadditive
/-- The tensor product on `Karoubi (O)` is `ℂ`-linear in each variable. -/
local instance olcKaroubiMonoidalLinear : MonoidalLinear ℂ (Karoubi (O)) := karoubi_monoidal_linear
/-- The property `projectionProperty (Dq).toComplexDagger` contains the unit and is closed under
    the tensor product. -/
local instance olcProjectionMonoidal : (projectionProperty (Dq).toComplexDagger).IsMonoidal :=
  DaggerKaroubi.projection_monoidal (Dq)

end SymPlGH.Evaluation.Symmetric
