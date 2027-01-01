module

public import SymPlGH.Evaluation.Symmetric.ReadingOrbit
public import SymPlGH.Evaluation.Symmetric.OrbitPointedLabels

/-!
# Closed values of the pointed cut category at the points of the orbit

See Lemma 17.16. The closed scalars of the pointed cut
category of a selected orbit are the functions on the orbit (`orbitCutRead`, through the unit read of
the orbit quotient). They are multiplicative (`orbitCutRead_comp`), and a monoidal linear functor into
the pointed cut category reads a scalar `c` as the constant function `c` (`orbitCutRead_closed`).

A roster cut `L` of the cut groupoid is cut at a left point `x` and a right point `y`. A closed scalar
`s` acts on `L` from the right by its value at `y` and from the left by its value at `x`
(`rosterCut_rightUnit`, `rosterCut_leftUnit`). So for `ρ : 𝟙 → Y` the square of `L ◁ ρ` is
`ρ ρ*` evaluated at `y` (`rosterCut_whiskerLeft_square`), and the square of `ρ ▷ L` is `ρ ρ*`
evaluated at `x` (`rosterCut_whiskerRight_square`).

The Hom spaces out of a label of a category with positive labels carry the scalar form `⟨u, v⟩`,
`u ≫ v* = ⟨u, v⟩ • 𝟙`, with the Cauchy–Schwarz inequality (`PositiveLabels.coeff_normSq_le`). In
particular `u ≫ v* = 𝟙` gives `1 ≤ ⟨u, u⟩ ⟨v, v⟩` (`PositiveLabels.one_le_of_comp_adjoint_eq_id`):
this is the compression of a zigzag at one point.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger
open scoped InnerProductSpace

universe u v w u' v'

section UnitEnd

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- Left multiplication of an object by closed scalars carries composites of scalars to composites. -/
theorem leftUnitEnd_comp_unit (X : C) (a b : 𝟙_ C ⟶ 𝟙_ C) :
    leftUnitEnd X (a ≫ b) = leftUnitEnd X a ≫ leftUnitEnd X b := by
  simp only [leftUnitEnd, comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc]

/-- Left multiplication of an object by a closed scalar commutes with scalar multiplication. -/
theorem leftUnitEnd_smul_unit (X : C) (c : ℂ) (a : 𝟙_ C ⟶ 𝟙_ C) :
    leftUnitEnd X (c • a) = c • leftUnitEnd X a := by
  simp only [leftUnitEnd, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]

variable {P : Type*} (chart : UnitPointChart (C := C) P)

/-- A point projection times a closed scalar is the value of the scalar at the point. -/
theorem point_comp_read (x : P) (s : 𝟙_ C ⟶ 𝟙_ C) :
    chart.point x ≫ s = chart.read s x • chart.point x := by
  apply chart.read.injective
  funext z
  rw [chart.read_comp, map_smul]
  by_cases zx : z = x
  · subst zx
    simp
  · simp [zx]

end UnitEnd

section Karoubi

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]

/-- The monoidal structure on `Karoubi C`. -/
local instance orbitPointsKaroubiMonoidal : MonoidalCategory (Karoubi C) := IdempotentCompletion.monoidal

/-- The left action of a closed scalar of the idempotent completion on an object, read underneath. -/
theorem karoubi_leftUnit_f (X : Karoubi C) (s : 𝟙_ (Karoubi C) ⟶ 𝟙_ (Karoubi C)) :
    ((λ_ X).inv ≫ (s ▷ X) ≫ (λ_ X).hom).f = X.p ≫ (λ_ X.X).inv ≫ (s.f ▷ X.X) ≫ (λ_ X.X).hom := by
  change (X.p ≫ (λ_ X.X).inv) ≫ (s.f ⊗ₘ X.p) ≫ ((𝟙 (𝟙_ C) ⊗ₘ X.p) ≫ (λ_ X.X).hom) = _
  have hs : s.f ≫ 𝟙 (𝟙_ C) = s.f := Category.comp_id _
  rw [← Category.assoc (s.f ⊗ₘ X.p), tensorHom_comp_tensorHom, X.idem, hs, tensorHom_def']
  simp only [Category.assoc]
  erw [← leftUnitor_inv_naturality_assoc]
  rw [← Category.assoc X.p X.p, X.idem]

end Karoubi

section Positive

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  {d : MonoidalDagger Q} {Lab : Type w} (P₀ : PositiveLabels d Lab)

end Positive

section OrbitCut

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {d : ComplexDagger C} {N : CStarNorm d} [T : N.TensorContractive]
  {Ab : Type w} [Group Ab] (S : CompletedOrbitSelection N Ab)

/-- The monoidal structure on `N.Completed`. -/
local instance orbitPointsCompletedMonoidal : MonoidalCategory N.Completed := N.monoidalCompleted T
/-- The tensor product on `N.Completed` is additive in each variable. -/
local instance orbitPointsCompletedPreadditive : MonoidalPreadditive N.Completed := N.monoidal_completed_preadditive
/-- The tensor product on `N.Completed` is `ℂ`-linear in each variable. -/
local instance orbitPointsCompletedLinear : MonoidalLinear ℂ N.Completed := N.monoidal_completed_linear
/-- The identity of every object of the completion of `N` splits as a finite sum through the labels
    `S.labels.obj`. -/
local instance orbitPointsResolves : HasFiniteLabelResolutions N S.labels.obj := S.resolves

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
local instance orbitPointsCongruence : Congruence (closedOrbitRel (J)) :=
  completedOrbitCongruence N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The monoidal structure on `O`. -/
local instance orbitPointsMonoidal : MonoidalCategory (O) :=
  completedOrbitMonoidal N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The tensor product on `O` is additive in each variable. -/
local instance orbitPointsPreadditive : MonoidalPreadditive (O) :=
  completed_orbit_monoidal_preadditive N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The tensor product on `O` is `ℂ`-linear in each variable. -/
local instance orbitPointsLinear : MonoidalLinear ℂ (O) :=
  completed_orbit_monoidal_linear N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The monoidal structure on `Karoubi (O)`. -/
local instance orbitPointsKaroubiMonoidal' : MonoidalCategory (Karoubi (O)) := IdempotentCompletion.monoidal
/-- `Karoubi (O)` is a `ℂ`-linear category. -/
local instance orbitPointsKaroubiLinear : Linear ℂ (Karoubi (O)) := karoubiLinear ℂ
/-- The tensor product on `Karoubi (O)` is additive in each variable. -/
local instance orbitPointsKaroubiPreadditive : MonoidalPreadditive (Karoubi (O)) := karoubi_monoidal_preadditive
/-- The tensor product on `Karoubi (O)` is `ℂ`-linear in each variable. -/
local instance orbitPointsKaroubiMonoidalLinear : MonoidalLinear ℂ (Karoubi (O)) := karoubi_monoidal_linear
/-- The property `projectionProperty (Dq).toComplexDagger` contains the unit and is closed under
    the tensor product. -/
local instance orbitPointsProjectionMonoidal : (projectionProperty (Dq).toComplexDagger).IsMonoidal :=
  DaggerKaroubi.projection_monoidal (Dq)

/-- **The closed scalars of the pointed cut category as functions on the orbit** (Lemma 17.16). -/
def orbitCutRead (s : 𝟙_ (OC) ⟶ 𝟙_ (OC)) :
    letI := S.finiteLabels
    letI := (act)
    MulAction.orbit Ab S.point → ℂ :=
  letI := S.finiteLabels
  letI := (act)
  (chart).read (DaggerKaroubi.underlying _ s)

/-- **A closed scalar acts on a roster cut from the left by its value at the left point of the cut.** -/
theorem rosterCut_leftUnit
    (squares : ∀ {W X : N.Completed} (f : W ⟶ X),
      ∃ g : W ⟶ W, f ≫ N.dagger.adjoint f = g ≫ N.dagger.adjoint g)
    (r : letI := S.finiteLabels
      letI := (act)
      (Lq).ArrowRoster (chart)) (s : 𝟙_ (OC) ⟶ 𝟙_ (OC)) :
    letI := S.finiteLabels
    letI := (act)
    (λ_ ((orbitPositiveLabels N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
        S.labels.tensorIso S.point squares).obj r)).inv ≫
      (s ▷ ((orbitPositiveLabels N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
        S.labels.tensorIso S.point squares).obj r)) ≫
      (λ_ ((orbitPositiveLabels N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
        S.labels.tensorIso S.point squares).obj r)).hom =
      orbitCutRead S s r.1.as.val • 𝟙 _ := by
  let := S.finiteLabels
  let := (act)
  apply DaggerKaroubi.underlying_injective
  let R := (orbitPositiveLabels N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
    S.labels.tensorIso S.point squares).obj r
  change ((λ_ R.obj).inv ≫ (s.hom ▷ R.obj) ≫ (λ_ R.obj).hom).f = orbitCutRead S s r.1.as.val • R.obj.p
  rw [karoubi_leftUnit_f]
  change R.obj.p ≫ leftUnitEnd R.obj.X s.hom.f = _
  have hp : R.obj.p = leftUnitEnd R.obj.X ((chart).point r.1.as.val) :=
    (((Lq).representative (chart) r.2.2).passes).symm
  rw [hp, ← leftUnitEnd_comp_unit, point_comp_read, leftUnitEnd_smul_unit]
  rfl

local notation "P₀" => orbitPositiveLabels N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
  S.labels.tensorIso S.point
local notation "DC" => orbitCutDagger N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
  S.labels.tensorIso S.point

/-- In the orbit cut, the adjoint of the inverse left unitor is the left unitor. -/
theorem orbitCutDagger_leftUnitor_inv (X : OC) : (DC).adjoint (λ_ X).inv = (λ_ X).hom := by
  rw [← (DC).adjoint_leftUnitor, (DC).adjoint_adjoint]

/-- **The square of a closed vector whiskered on the left of a roster cut** is its closed square read at
the left point of the cut. -/
theorem rosterCut_whiskerRight_square
    (squares : ∀ {W X : N.Completed} (f : W ⟶ X),
      ∃ g : W ⟶ W, f ≫ N.dagger.adjoint f = g ≫ N.dagger.adjoint g)
    (r : letI := S.finiteLabels
      letI := (act)
      (Lq).ArrowRoster (chart)) {Y : OC} (ρ : 𝟙_ (OC) ⟶ Y) :
    letI := S.finiteLabels
    letI := (act)
    ((λ_ ((P₀ squares).obj r)).inv ≫ (ρ ▷ (P₀ squares).obj r)) ≫
        (DC).adjoint ((λ_ ((P₀ squares).obj r)).inv ≫ (ρ ▷ (P₀ squares).obj r)) =
      orbitCutRead S (ρ ≫ (DC).adjoint ρ) r.1.as.val • 𝟙 _ := by
  let := S.finiteLabels
  let := (act)
  rw [(DC).adjoint_comp, (DC).adjoint_whiskerRight, orbitCutDagger_leftUnitor_inv]
  simp only [Category.assoc]
  rw [← comp_whiskerRight_assoc]
  exact rosterCut_leftUnit S squares r (ρ ≫ (DC).adjoint ρ)

end OrbitCut

end SymPlGH.Evaluation.Symmetric
