module

public import SymPlGH.Literature.CompactOpeningSelectedOrbit
public import SymPlGH.Literature.CompactOpeningCompletedOrbit
public import SymPlGH.Literature.CompactOpeningStructuralKaroubiBraided
public import SymPlGH.Literature.CompactOpeningDaggerKaroubi

/-!
# One instance of each structure of the quotient of a selected orbit and of its idempotent completion

The labels of a selected orbit have finite resolutions (`CompletedOrbitSelection.canonicalResolves`), its finite-orbit
relation is a congruence, its quotient carries the additive, linear and monoidal structures of the completion
(`completedOrbitQuotientPreadditive`, `completedOrbitQuotientLinear`, `completedOrbitMonoidal`), and its idempotent
completion and projections carry theirs (`completedOrbitKaroubiMonoidal`, `completedOrbitKaroubiLinear`,
`completedOrbitProjectionsMonoidal`, …). Each is declared once, with high priority and for these orbit constructions
only, so that every context finds the same term for them: the pointed cut category of a selected orbit then carries
syntactically equal structures wherever it is formed.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory ComplexDagger

universe u v w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : ComplexDagger C}

/-- The monoidal structure on `N.Completed`. -/
local instance canonicalCompletedMonoidal (N : CStarNorm d) [T : N.TensorContractive] :
    MonoidalCategory N.Completed :=
  N.monoidalCompleted T

/-- The tensor product on `N.Completed` is additive in each variable. -/
local instance canonicalCompletedPreadditive (N : CStarNorm d) [N.TensorContractive] :
    MonoidalPreadditive N.Completed :=
  N.monoidal_completed_preadditive

/-- The tensor product on `N.Completed` is `ℂ`-linear in each variable. -/
local instance canonicalCompletedLinear (N : CStarNorm d) [N.TensorContractive] : MonoidalLinear ℂ N.Completed :=
  N.monoidal_completed_linear

/-- **The labels of a selected orbit have finite resolutions**, as the one instance of every context. -/
instance (priority := high) CompletedOrbitSelection.canonicalResolves {N : CStarNorm d} [N.TensorContractive]
    {A : Type w} [Group A] (S : CompletedOrbitSelection N A) : HasFiniteLabelResolutions N S.labels.obj :=
  S.resolves

/-! The finite-orbit relation of a selected orbit respects composition, and its quotient carries the tensor of the
completion, as the one instance of every context. -/
attribute [instance high] completedOrbitCongruence completedOrbitMonoidal completed_orbit_monoidal_preadditive
  completed_orbit_monoidal_linear

section Karoubi

variable (N : CStarNorm d) [T : N.TensorContractive] (D : MonoidalDagger N.Completed)
  (dagger : D.toComplexDagger = N.dagger) {A : Type w} [Group A] (L : A → N.Completed)
  (inverse : ∀ a, TensorInverse (L a)) (unitIso : L 1 ≅ 𝟙_ N.Completed)
  (tensorIso : ∀ a b, L a ⊗ L b ≅ L (a * b)) (y : completedUnitSpectrum N) [HasFiniteLabelResolutions N L]

local notation "Oq" => CategoryTheory.Quotient
  (closedOrbitRel (completedOrbitIdeal N D dagger L inverse unitIso tensorIso y))

/-- **The additive structure of the quotient of a selected orbit**, as the one instance of every context. -/
instance (priority := high) completedOrbitQuotientPreadditive : Preadditive (Oq) :=
  inferInstance

/-- **The linear structure of the quotient of a selected orbit**, as the one instance of every context. -/
instance (priority := high) completedOrbitQuotientLinear : Linear ℂ (Oq) :=
  inferInstance

/-- **The tensor of the idempotent completion of the quotient of a selected orbit**, as the one instance of every
context. -/
instance (priority := high) completedOrbitKaroubiMonoidal : MonoidalCategory (Idempotents.Karoubi (Oq)) :=
  IdempotentCompletion.monoidal

/-- **The linear structure of the idempotent completion of the quotient of a selected orbit**, as the one instance of
every context. -/
instance (priority := high) completedOrbitKaroubiLinear : Linear ℂ (Idempotents.Karoubi (Oq)) :=
  karoubiLinear ℂ

/-- **The tensor of the idempotent completion of the quotient is additive in each variable**, as the one instance of
every context. -/
instance (priority := high) completedOrbitKaroubiMonoidalPreadditive :
    MonoidalPreadditive (Idempotents.Karoubi (Oq)) :=
  karoubi_monoidal_preadditive

/-- **The tensor of the idempotent completion of the quotient is linear in each variable**, as the one instance of
every context. -/
instance (priority := high) completedOrbitKaroubiMonoidalLinear : MonoidalLinear ℂ (Idempotents.Karoubi (Oq)) :=
  karoubi_monoidal_linear

/-- **The projections of the quotient of a selected orbit are closed under the tensor**, as the one instance of every
context. -/
instance (priority := high) completedOrbitProjectionsMonoidal :
    (projectionProperty
      (completedOrbitMonoidalDagger N D dagger L inverse unitIso tensorIso y).toComplexDagger).IsMonoidal :=
  DaggerKaroubi.projection_monoidal _

end Karoubi


end SymPlGH.CompactOpening
