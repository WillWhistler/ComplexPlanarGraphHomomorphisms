module

public import SymPlGH.Evaluation.Symmetric.OrbitLabelCount
public import SymPlGH.Evaluation.Symmetric.LabelLength

/-!
# Tensor products of the labels of the pointed cut category of an orbit

Lemma 17.16 (the labels of the regular fibre are the arrows
of a finite pointed groupoid presentation).

The labels of the pointed cut category of a selected orbit are the cuts of the representatives of the
arrows of the cut groupoid. The tensor product of the cuts of two arrows `f : a → b` and `g : b' → c` is
zero when `b ≠ b'` (the projection of the tensor product vanishes, `orbitRoster_tensor_id_eq_zero`)
and isomorphic to the cut of `f ≫ g` when `b = b'` (`orbitRoster_tensor_iso`). So a tensor product of
two labels has length at most one (`orbitCut_pointedLabels_card_tensor`). The labels are arrows of a
groupoid, not invertible objects: the tensor product of two labels can vanish.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger

namespace PointedLabels

variable {Q : Type*} [Category Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  {d : MonoidalDagger Q} {Lab : Type} [Fintype Lab] (P : PointedLabels d Lab)

end PointedLabels

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : ComplexDagger C} (N : CStarNorm d) [T : N.TensorContractive]

/-- The monoidal structure on `N.Completed`. -/
noncomputable local instance oltCompletedMonoidal : MonoidalCategory N.Completed :=
  N.monoidalCompleted T
/-- The tensor product on `N.Completed` is additive in each variable. -/
local instance oltCompletedPreadditive : MonoidalPreadditive N.Completed :=
  N.monoidal_completed_preadditive
/-- The tensor product on `N.Completed` is `ℂ`-linear in each variable. -/
local instance oltCompletedLinear : MonoidalLinear ℂ N.Completed := N.monoidal_completed_linear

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
local instance oltCongruence : Congruence (closedOrbitRel (J)) :=
  completedOrbitCongruence N D dagger L labelInverse unitIso tensorIso y
/-- The monoidal structure on `O`. -/
local instance oltMonoidal : MonoidalCategory (O) :=
  completedOrbitMonoidal N D dagger L labelInverse unitIso tensorIso y
/-- The tensor product on `O` is additive in each variable. -/
local instance oltPreadditive : MonoidalPreadditive (O) :=
  completed_orbit_monoidal_preadditive N D dagger L labelInverse unitIso tensorIso y
/-- The tensor product on `O` is `ℂ`-linear in each variable. -/
local instance oltLinear : MonoidalLinear ℂ (O) :=
  completed_orbit_monoidal_linear N D dagger L labelInverse unitIso tensorIso y
/-- The monoidal structure on `Karoubi (O)`. -/
local instance oltKaroubiMonoidal : MonoidalCategory (Karoubi (O)) := IdempotentCompletion.monoidal
/-- `Karoubi (O)` is a `ℂ`-linear category. -/
local instance oltKaroubiLinear : Linear ℂ (Karoubi (O)) := karoubiLinear ℂ
/-- The tensor product on `Karoubi (O)` is additive in each variable. -/
local instance oltKaroubiPreadditive : MonoidalPreadditive (Karoubi (O)) := karoubi_monoidal_preadditive
/-- The tensor product on `Karoubi (O)` is `ℂ`-linear in each variable. -/
local instance oltKaroubiMonoidalLinear : MonoidalLinear ℂ (Karoubi (O)) := karoubi_monoidal_linear
/-- The property `projectionProperty (Dq).toComplexDagger` contains the unit and is closed under
    the tensor product. -/
local instance oltProjectionMonoidal : (projectionProperty (Dq).toComplexDagger).IsMonoidal :=
  DaggerKaroubi.projection_monoidal (Dq)

end SymPlGH.Evaluation.Symmetric
