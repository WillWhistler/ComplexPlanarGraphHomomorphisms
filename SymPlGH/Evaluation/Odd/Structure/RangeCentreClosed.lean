module

public import SymPlGH.Evaluation.Odd.Structure.CrossedLoopsRanges
public import SymPlGH.Evaluation.Odd.Structure.CentreMulClosed

/-!
# The centre of a range vacuum is closed under the product (Lemma 15.17)

See Lemma 15.17.

For a vacuum on the range of a projection (`RangePassage`), through the underlying maps of the ranges
(`RangePassage.und_sepMorW`): `RangePassage.tensor_sepMorW_mul`, `(Z ⊗ Z) m Z = (Z ⊗ Z) m`
(`VacuumPassage.tensor_loopProj_mul_loopProj`); the idempotence is `RangePassage.sepMorW_idem`.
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

namespace RangePassage

variable {D : MonoidalDagger C} {H : C} (B : RangePassage D H)

/-- **The centre is closed under the product**, on the range: `(Z ⊗ Z) m Z = (Z ⊗ Z) m`. -/
theorem tensor_sepMorW_mul :
    (sepMorW D B.mul B.unit B.self ⊗ₘ sepMorW D B.mul B.unit B.self) ≫ B.mul ≫ sepMorW D B.mul B.unit B.self =
      (sepMorW D B.mul B.unit B.self ⊗ₘ sepMorW D B.mul B.unit B.self) ≫ B.mul := by
  have h := congrArg (DaggerKaroubi.underlying D.toComplexDagger) B.toVacuumPassage.tensor_loopProj_mul_loopProj
  change (DaggerKaroubi.underlying D.toComplexDagger
      (sepMorW (DaggerKaroubi.monoidalDagger D) B.rMul B.rUnit B.rPass.map) ⊗ₘ
      DaggerKaroubi.underlying D.toComplexDagger
        (sepMorW (DaggerKaroubi.monoidalDagger D) B.rMul B.rUnit B.rPass.map)) ≫ B.mul ≫
      DaggerKaroubi.underlying D.toComplexDagger
        (sepMorW (DaggerKaroubi.monoidalDagger D) B.rMul B.rUnit B.rPass.map) =
    (DaggerKaroubi.underlying D.toComplexDagger
      (sepMorW (DaggerKaroubi.monoidalDagger D) B.rMul B.rUnit B.rPass.map) ⊗ₘ
      DaggerKaroubi.underlying D.toComplexDagger
        (sepMorW (DaggerKaroubi.monoidalDagger D) B.rMul B.rUnit B.rPass.map)) ≫ B.mul at h
  rwa [B.und_sepMorW] at h

end RangePassage

end SymPlGH.Evaluation.Odd.Structure
