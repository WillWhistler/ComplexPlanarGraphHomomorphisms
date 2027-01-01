module

public import SymPlGH.Evaluation.Odd.Structure.CrossedLoopsRanges

/-!
# A state fixed by the separability projection is crossed-central (Lemma 15.17)

Lemma 15.17 (the crossed centralizer `L(X)` is the equalizer of `λ` and `κ := ρ c`, and its actual orthogonal
projection is the crossed action of the separability cup), for the regular bimodule of a vacuum on the range of a
projection.

For a range passage `B` on `H` (`RangePassage`):

* `RangePassage.crossed_of_sepMorW`: a state on the range fixed by the separability projection
  `Z = sepMorW D mul unit self` is crossed-central, `(1 ⊗ c) m = (1 ⊗ c) s m`; this is `comp_loopProj_eq_iff` for the
  regular bimodule of the vacuum of the ranges, read on the underlying maps;
* `RangePassage.central_of_sepMorW`: if moreover the self-passage carries `c ⊗ 1` to `1 ⊗ c` as it carries the unit,
  the state is central, `ρ⁻¹ (1 ⊗ c) m = λ⁻¹ (c ⊗ 1) m`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.ComplexDagger SymPlGH.CompactOpening
open SymPlGH.Evaluation.Symmetric (sepMorW)

attribute [local instance] karoubiLinear
attribute [local instance] SymPlGH.IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

namespace RangePassage

variable {D : MonoidalDagger C} {H : C} (B : RangePassage D H)

/-- **A state on the range fixed by the separability projection is crossed-central**: `(1 ⊗ c) m = (1 ⊗ c) s m`. -/
theorem crossed_of_sepMorW {c : 𝟙_ C ⟶ H} (hce : c ≫ B.e = c)
    (hZ : c ≫ sepMorW D B.mul B.unit B.self = c) :
    (H ◁ c) ≫ B.mul = (H ◁ c) ≫ B.self ≫ B.mul := by
  let rc : 𝟙_ (DaggerKaroubi D.toComplexDagger) ⟶ B.rObj :=
    RangeMaps.rangeHom c (by change 𝟙 (𝟙_ C) ≫ c ≫ B.e = c; rw [Category.id_comp, hce])
  have hfix : rc ≫ B.toVacuumPassage.regular.loopProj = rc := by
    rw [VacuumPassage.regular_loopProj]
    apply DaggerKaroubi.underlying_injective D.toComplexDagger
    change c ≫ DaggerKaroubi.underlying D.toComplexDagger
      (sepMorW (DaggerKaroubi.monoidalDagger D) B.rMul B.rUnit B.rPass.map) = c
    rw [B.und_sepMorW]
    exact hZ
  have h := (B.toVacuumPassage.regular.comp_loopProj_eq_iff rc).mp hfix
  have hu := congrArg (DaggerKaroubi.underlying D.toComplexDagger) h
  change (B.e ⊗ₘ c) ≫ B.mul = (B.e ⊗ₘ c) ≫ B.self ≫ B.mul at hu
  rwa [B.e_tensor_mul, ← Category.assoc, B.e_tensor_self, Category.assoc] at hu

/-- **A state fixed by the separability projection and passed by the self-passage as the unit is central**:
`ρ⁻¹ (1 ⊗ c) m = λ⁻¹ (c ⊗ 1) m`. -/
theorem central_of_sepMorW {c : 𝟙_ C ⟶ H} (hce : c ≫ B.e = c)
    (hZ : c ≫ sepMorW D B.mul B.unit B.self = c)
    (hcX : (λ_ H).inv ≫ (c ▷ H) ≫ B.self = B.e ≫ (ρ_ H).inv ≫ (H ◁ c)) :
    (ρ_ H).inv ≫ (H ◁ c) ≫ B.mul = (λ_ H).inv ≫ (c ▷ H) ≫ B.mul := by
  have hcr := B.crossed_of_sepMorW hce hZ
  have hX : (λ_ H).inv ≫ (c ▷ H) ≫ (B.e ⊗ₘ B.e) = B.e ≫ (ρ_ H).inv ≫ (H ◁ c) ≫ B.self := by
    rw [← B.self_self, ← reassoc_of% hcX]
  have hl : (λ_ H).inv ≫ (c ▷ H) ≫ B.mul = B.e ≫ (ρ_ H).inv ≫ (H ◁ c) ≫ B.self ≫ B.mul := by
    rw [← reassoc_of% hX, B.tensor_mul]
  rw [hl, ← hcr]
  have he : B.e ≫ (ρ_ H).inv ≫ (H ◁ c) = (ρ_ H).inv ≫ (B.e ⊗ₘ c) := by
    rw [MonoidalCategory.tensorHom_def, ← MonoidalCategory.rightUnitor_inv_naturality_assoc]
  rw [reassoc_of% he, B.e_tensor_mul]

end RangePassage

end SymPlGH.Evaluation.Odd.Structure
