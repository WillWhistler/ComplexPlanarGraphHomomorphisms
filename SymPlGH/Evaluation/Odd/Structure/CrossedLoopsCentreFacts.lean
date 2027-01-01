module

public import SymPlGH.Evaluation.Odd.Structure.CrossedLoopsRanges

/-!
# The unit and the cup of a vacuum with its centre projection (Lemma 15.17)

Lemma 15.17 (the vacuum `B` with its centre projection `Z` and its block dimension `d_B`).

For a vacuum with its centre projection `Z = sepMorW m η s` (`VacuumCentre`):

* `VacuumCentre.unit_centre`: the unit lies in the centre, `η Z = η`: the unit is crossed-central for the regular
  bimodule, whose loop projection is `Z`;
* `VacuumCentre.cup_centre`: `η m^* (Z ⊗ Z) m = d_B⁻¹ η`: `Z` is a module map over its crossed-central range
  (`BlockBimodule.left_loopProj_of_crossed`), so `(Z ⊗ Z) m = (1 ⊗ Z) m Z`, and the centre column gives `d_B⁻¹`;
* `RangeCentre.unit_sepMorW`, `RangeCentre.cup_sepMorW`: the same on the range of a projection, through the
  underlying maps of the ranges (`RangeCentre.toVacuumCentre`, `RangePassage.und_sepMorW`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory Idempotents SymPlGH SymPlGH.Evaluation.Symmetric
open SymPlGH.ComplexDagger SymPlGH.CompactOpening

attribute [local instance] karoubiLinear
attribute [local instance] SymPlGH.IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

namespace VacuumCentre

variable {D : MonoidalDagger C} (V : VacuumCentre D)

/-- **The unit lies in the centre**: `η Z = η`. -/
theorem unit_centre : V.unit ≫ sepMorW D V.mul V.unit V.self.map = V.unit :=
  V.regular.comp_loopProj_of_crossed V.unit V.regular_unit_crossed

/-- **The cup cut by the centre on both legs**: `η m^* (Z ⊗ Z) m = d_B⁻¹ η`. -/
theorem cup_centre : V.unit ≫ D.adjoint V.mul ≫
    (sepMorW D V.mul V.unit V.self.map ⊗ₘ sepMorW D V.mul V.unit V.self.map) ≫ V.mul =
      ((V.dB : ℂ))⁻¹ • V.unit := by
  have hm := V.regular.left_loopProj_of_crossed V.regular.loopProj V.regular.loopProj_crossed
  change (V.obj ◁ sepMorW D V.mul V.unit V.self.map) ≫ V.mul ≫ sepMorW D V.mul V.unit V.self.map =
    (sepMorW D V.mul V.unit V.self.map ▷ V.obj) ≫ (V.obj ◁ sepMorW D V.mul V.unit V.self.map) ≫ V.mul at hm
  rw [MonoidalCategory.tensorHom_def, Category.assoc, ← hm, ← Category.assoc (D.adjoint V.mul),
    ← Category.assoc (D.adjoint V.mul ≫ _), Category.assoc (D.adjoint V.mul), V.centre_column,
    Linear.smul_comp, Category.id_comp, Linear.comp_smul, V.unit_centre]

end VacuumCentre

namespace RangeCentre

variable {D : MonoidalDagger C} {H : C} (B : RangeCentre D H)

/-- **The unit lies in the centre**, on the range: `η Z = η`. -/
theorem unit_sepMorW : B.unit ≫ sepMorW D B.mul B.unit B.self = B.unit := by
  have h := congrArg (DaggerKaroubi.underlying D.toComplexDagger) B.toVacuumCentre.unit_centre
  change B.unit ≫ DaggerKaroubi.underlying D.toComplexDagger
    (sepMorW (DaggerKaroubi.monoidalDagger D) B.rMul B.rUnit B.rPass.map) = B.unit at h
  rwa [B.und_sepMorW] at h

/-- **The cup cut by the centre on both legs**, on the range: `η m^* (Z ⊗ Z) m = d_B⁻¹ η`. -/
theorem cup_sepMorW : B.unit ≫ D.adjoint B.mul ≫
    (sepMorW D B.mul B.unit B.self ⊗ₘ sepMorW D B.mul B.unit B.self) ≫ B.mul = ((B.dB : ℂ))⁻¹ • B.unit := by
  have h := congrArg (DaggerKaroubi.underlying D.toComplexDagger) B.toVacuumCentre.cup_centre
  change B.unit ≫ D.adjoint B.mul ≫ (DaggerKaroubi.underlying D.toComplexDagger
    (sepMorW (DaggerKaroubi.monoidalDagger D) B.rMul B.rUnit B.rPass.map) ⊗ₘ
      DaggerKaroubi.underlying D.toComplexDagger
        (sepMorW (DaggerKaroubi.monoidalDagger D) B.rMul B.rUnit B.rPass.map)) ≫ B.mul =
    ((B.dB : ℂ))⁻¹ • B.unit at h
  rwa [B.und_sepMorW] at h

end RangeCentre

end SymPlGH.Evaluation.Odd.Structure
