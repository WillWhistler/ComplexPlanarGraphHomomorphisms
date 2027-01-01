module

public import SymPlGH.Evaluation.Ordinary.Palette.CutRosterCount
public import SymPlGH.Evaluation.Symmetric.OrbitCutRightShift

/-!
# A label with agreeing unit actions fixes the unit points of the orbit

Lemma 17.16 (the fermion moves every label of the fibre but no unit point),
Lemmas 17.19 and 17.26. When the left and right actions of the unit
endomorphisms agree on a label, its transport of the unit endomorphisms is the identity, so it fixes every unit
point of the orbit (`orbitPoint_fixed_of_central`, from `orbitPoint_transport`); the roster shift by such a label
keeps the left unit point of every roster label (`rosterLeftPoint_shift_of_central`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Evaluation.Symmetric

universe u

section Cut

variable {C : Type u} [Category.{0} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {d : ComplexDagger C} {N : CStarNorm d} [T : N.TensorContractive]
  {Ab : Type} [Group Ab] (S : CompletedOrbitSelection N Ab)

/-- The monoidal structure on `N.Completed`. -/
local instance fermionPointCompletedMonoidal : MonoidalCategory N.Completed := N.monoidalCompleted T
/-- The tensor product on `N.Completed` is additive in each variable. -/
local instance fermionPointCompletedPreadditive : MonoidalPreadditive N.Completed := N.monoidal_completed_preadditive
/-- The tensor product on `N.Completed` is `ℂ`-linear in each variable. -/
local instance fermionPointCompletedLinear : MonoidalLinear ℂ N.Completed := N.monoidal_completed_linear
/-- The identity of every object of the completion of `N` splits as a finite sum through the labels
    `S.labels.obj`. -/
local instance fermionPointResolves : HasFiniteLabelResolutions N S.labels.obj := S.resolves

local notation "Jo" => completedOrbitIdeal N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "Oq" => CategoryTheory.Quotient (closedOrbitRel (Jo))
local notation "act" => completedUnitAction N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso
local notation "chart" => completedOrbitUnitPointChart N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "Lq" => completedOrbitCutLabels N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point

/-- `closedOrbitRel (Jo)` is a congruence on morphisms. -/
local instance fermionPointCongruence : Congruence (closedOrbitRel (Jo)) :=
  completedOrbitCongruence N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The monoidal structure on `Oq`. -/
local instance fermionPointMonoidal : MonoidalCategory (Oq) :=
  completedOrbitMonoidal N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The tensor product on `Oq` is additive in each variable. -/
local instance fermionPointPreadditive : MonoidalPreadditive (Oq) :=
  completed_orbit_monoidal_preadditive N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The tensor product on `Oq` is `ℂ`-linear in each variable. -/
local instance fermionPointLinear : MonoidalLinear ℂ (Oq) :=
  completed_orbit_monoidal_linear N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point


/-- **A label with agreeing unit actions fixes the unit points of the orbit**: its transport of the unit
endomorphisms is the identity, and the transport moves the unit point of `x` to that of `a⁻¹ • x`. -/
theorem orbitPoint_fixed_of_central (a : Ab) (h : OrbitUnitCentral S (S.labels.obj a))
    (x : (letI := S.finiteLabels; letI := (act); MulAction.orbit Ab S.point)) :
    letI := S.finiteLabels
    letI := (act)
    a⁻¹ • x = x := by
  classical
  let := S.finiteLabels
  let := (act)
  apply UnitPointChart.point_injective (chart)
  rw [← orbitPoint_transport N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso S.labels.tensorIso
    S.point a x]
  apply (rightUnitEnd_bijective ((Lq).inverse a)).1
  rw [rightUnitEnd_unitTransport]
  exact h _

/-- **The roster shift by a label with agreeing unit actions keeps the left unit point** of every roster label. -/
theorem rosterLeftPoint_shift_of_central (a : Ab) (h : OrbitUnitCentral S (S.labels.obj a)) (r : OrbitRoster S) :
    letI := S.finiteLabels
    letI := (act)
    rosterLeftPoint S (rosterShift S a r) = rosterLeftPoint S r := by
  let := S.finiteLabels
  let := (act)
  rw [rosterLeftPoint_shift]
  exact orbitPoint_fixed_of_central S a h _

end Cut

end SymPlGH.Evaluation.Ordinary.Palette
