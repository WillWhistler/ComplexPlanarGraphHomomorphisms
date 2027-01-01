module

public import SymPlGH.Evaluation.Symmetric.OrbitCutFibre
public import SymPlGH.Evaluation.Ordinary.Palette.StandardCupGradedCoords
public import SymPlGH.Evaluation.Ordinary.Palette.CutRosterCount

/-!
# Standard graded cups in the regular fibre of the pointed cut category

See Lemmas 17.16 and 17.19 and Section 17. In the
regular weak fibre of a reading in the pointed cut category over the roster (`orbitCutRegularFibre`), a standard cup
graded by the total projection of orthonormal points has unitary coefficients on them
(`orbitCut_coord_unitary_of_graded`): the statement `CupStandard.coord_unitary_of_graded` at a roster label, which
exists (`exists_rosterLeftPoint_base`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger
open scoped Matrix

universe u

variable {C : Type u} [Category.{0} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {d : ComplexDagger C} {N : CStarNorm d} [T : N.TensorContractive]
  {Ab : Type} [Group Ab] (S : CompletedOrbitSelection N Ab)

/-- The monoidal structure on `N.Completed`. -/
local instance gradedCoordsCompletedMonoidal : MonoidalCategory N.Completed := N.monoidalCompleted T
/-- The tensor product on `N.Completed` is additive in each variable. -/
local instance gradedCoordsCompletedPreadditive : MonoidalPreadditive N.Completed := N.monoidal_completed_preadditive
/-- The tensor product on `N.Completed` is `ℂ`-linear in each variable. -/
local instance gradedCoordsCompletedLinear : MonoidalLinear ℂ N.Completed := N.monoidal_completed_linear
/-- The identity of every object of the completion of `N` splits as a finite sum through the labels
    `S.labels.obj`. -/
local instance gradedCoordsResolves : HasFiniteLabelResolutions N S.labels.obj := S.resolves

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
local instance gradedCoordsCongruence : Congruence (closedOrbitRel (J)) :=
  completedOrbitCongruence N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The monoidal structure on `O`. -/
local instance gradedCoordsMonoidal : MonoidalCategory (O) :=
  completedOrbitMonoidal N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The tensor product on `O` is additive in each variable. -/
local instance gradedCoordsPreadditive : MonoidalPreadditive (O) :=
  completed_orbit_monoidal_preadditive N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The tensor product on `O` is `ℂ`-linear in each variable. -/
local instance gradedCoordsLinear : MonoidalLinear ℂ (O) :=
  completed_orbit_monoidal_linear N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The monoidal structure on `Karoubi (O)`. -/
local instance gradedCoordsKaroubiMonoidal' : MonoidalCategory (Karoubi (O)) := IdempotentCompletion.monoidal
/-- `Karoubi (O)` is a `ℂ`-linear category. -/
local instance gradedCoordsKaroubiLinear : Linear ℂ (Karoubi (O)) := karoubiLinear ℂ
/-- The tensor product on `Karoubi (O)` is additive in each variable. -/
local instance gradedCoordsKaroubiPreadditive : MonoidalPreadditive (Karoubi (O)) := karoubi_monoidal_preadditive
/-- The tensor product on `Karoubi (O)` is `ℂ`-linear in each variable. -/
local instance gradedCoordsKaroubiMonoidalLinear : MonoidalLinear ℂ (Karoubi (O)) := karoubi_monoidal_linear
/-- The property `projectionProperty (Dq).toComplexDagger` contains the unit and is closed under
    the tensor product. -/
local instance gradedCoordsProjectionMonoidal : (projectionProperty (Dq).toComplexDagger).IsMonoidal :=
  DaggerKaroubi.projection_monoidal (Dq)

variable {L : Type} {A : Alphabet L}

/-- **The coefficients of a standard graded cup at the pointed cut category are unitary** (Lemmas 17.19 and 17.16):
if the cup `ω` is standard in the regular fibre over the roster, `u` are orthonormal points of the object of `X` with
total projection `E`, the read cup is graded by `E`, and it has the coefficient `C a b` on the tensor of the points
`a` and `b`, then `C` is unitary. -/
theorem orbitCut_coord_unitary_of_graded
    (squares : ∀ {W X : N.Completed} (f : W ⟶ X),
      ∃ g : W ⟶ W, f ≫ N.dagger.adjoint f = g ≫ N.dagger.adjoint g)
    (R : GeneratedReading (orbitCutDagger N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
      S.labels.unitIso S.labels.tensorIso S.point) A) {X : Word L} (ω : A.homSpan .empty (.tensor X X))
    (hstd : Ordinary.CupStandard (orbitCutRegularFibre S squares R) ω) {k : ℕ} (u : Fin k → (𝟙_ (OC) ⟶ R.w X))
    (horth : ∀ i j, u j ≫ (orbitCutDagger N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
      S.labels.unitIso S.labels.tensorIso S.point).adjoint (u i) = if i = j then 𝟙 _ else 0) (E : R.w X ⟶ R.w X)
    (hsum : ∑ a, (orbitCutDagger N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
      S.labels.unitIso S.labels.tensorIso S.point).adjoint (u a) ≫ u a = E)
    (hgr : Ordinary.Palette.readCup R ω ≫ (E ▷ R.w X) = Ordinary.Palette.readCup R ω ≫ (R.w X ◁ E))
    (C : Matrix (Fin k) (Fin k) ℂ)
    (hC : ∀ a b, Ordinary.Palette.readCup R ω ≫ (orbitCutDagger N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
      S.labels.unitIso S.labels.tensorIso S.point).adjoint (OpenedPoints.tensorPt (u a) (u b)) = C a b • 𝟙 _) :
    C * Cᴴ = 1 := by
  let := S.finiteLabels
  have : ∀ X Y : OC, FiniteDimensional ℂ (X ⟶ Y) :=
    (orbitCut_pointedLabels N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
      S.labels.tensorIso S.point squares).1
  obtain ⟨l, -⟩ := Ordinary.Palette.exists_rosterLeftPoint_base S
  exact Ordinary.CupStandard.coord_unitary_of_graded (orbitRosterPointed S squares) R ω u hstd horth E hsum hgr l C hC

end SymPlGH.Evaluation.Symmetric
