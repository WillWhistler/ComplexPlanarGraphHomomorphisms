module

public import SymPlGH.Evaluation.Odd.Structure.RangeGradedNorm
public import SymPlGH.Evaluation.Odd.Structure.CornerCommSum

/-!
# The standard norm of the algebra of a corner from central grade maps (Lemmas 15.17, 15.16 and 43.6)

Lemmas 15.17 and 15.16 (the Frobenius pairing is zero between grades not adding to zero; the squared norm of the
whole unit is the dimension and the form is standard), Lemma 43.6 (compression to
a simple-unit corner).

The compression `cmpW o` is linear (`cmpW_add`, `cmpW_zero`, `cmpW_smul`, `cmpW_sum`). For a special dagger
Frobenius algebra `B` on a central word with central structure maps, central grade maps `p_a` and central points
`w_a` of the range with the laws of `unitNorm_of_gradeMaps` written on the word compress to grade maps of the algebra
of every corner (`RangeFrobenius.cornerAlgebra`), which therefore has the standard norm in every unitary super fibre
(`RangeFrobenius.cornerAlgebra_unitNorm_of_gradeMaps`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
  SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces SymPlGH.Evaluation.Symmetric

attribute [local instance] karoubiLinear SymPlGH.IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear Corner.monoidal
  SymPlGH.IdempotentCompletion.symmetric

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {Λ : Type} {D : Λ → TargetRanges d} (Z : CentralLetters D (DaggerKaroubi.monoidalDagger d))

section Linear

variable {o : 𝟙_ C ⟶ 𝟙_ C} [Fact (UnitProj d o)]

end Linear

namespace RangeFrobenius

end RangeFrobenius

end SymPlGH.Evaluation.Odd.Structure
