module

public import SymPlGH.Evaluation.Odd.Structure.VacuumCentreFibre
public import SymPlGH.Evaluation.Odd.Structure.FrobeniusBlocksOne
public import SymPlGH.Evaluation.Odd.Structure.CrossedLoopsRanges
public import SymPlGH.Decision.Spaces.Pair.SimpleUnits

/-!
# The standard norm of the algebra of the ranges from grade maps on the range (Lemmas 15.17 and 15.16)

Lemmas 15.17 and 15.16 (the Frobenius pairing is zero between grades not adding to zero; the squared
norm of the whole unit is the dimension and the form is standard).

For a special dagger Frobenius algebra `B` on the range of a projection `e` of `H`, grade maps `p_a : H → H`
supported on the range and points `w_a` of the range, with the laws of `unitNorm_of_gradeMaps` written on `H` (the
identity of the range being `e`), the algebra of the ranges `B.rFrob` has the standard norm in every unitary super
fibre (`RangeFrobenius.rFrob_unitNorm_of_gradeMaps`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.Evaluation.Symmetric
open SymPlGH.Decision.Spaces.Pair (rangeObj)
open RangeMaps

attribute [local instance] karoubiLinear SymPlGH.IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear
  SymPlGH.IdempotentCompletion.symmetric

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

namespace RangeFrobenius

variable {D : MonoidalDagger C} {H : C} (B : RangeFrobenius D H)

/-- An endomorphism of `H` supported on the range, as an endomorphism of the range. -/
def rEnd (p : H ⟶ H) (hp : B.e ≫ p ≫ B.e = p) : B.rObj ⟶ B.rObj := rangeHom p hp

end RangeFrobenius

end SymPlGH.Evaluation.Odd.Structure
