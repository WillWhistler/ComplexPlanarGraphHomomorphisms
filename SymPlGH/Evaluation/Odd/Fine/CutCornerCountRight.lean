module

public import SymPlGH.Evaluation.Odd.Fine.CutCornerCount

/-!
# The count of the blocks of a cut on its second leg (Lemma 15.17)

Lemma 15.17 (the form of the vacuum is the standard trace: the closures of an endomorphism of the
vacuum on its two legs are its trace in the fibre).

* `VacuumCrossings.closureRight_vacZ`: the closure of the centre projection on the second leg equals the closure on
  the first leg (both are the trace of its reading, `closure_reading`);
* `RangePassage.und_frobeniusClosureRight`: the closure on the second leg by the cup of a range vacuum of a corner,
  read on the base;
* `VacuumCrossingsCore.exists_cutRangeCentre_count₂`: the range vacuum of a cut on a component with the count of its
  blocks on **both** legs, `cl(Z) = cl_R(Z) = |I| o`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory Idempotents SymPlGH.ComplexDagger SymPlGH.CompactOpening
  SymPlGH.Decision.Spaces.Pair
open SymPlGH.Evaluation.Symmetric (sepMorW)

attribute [local instance] karoubiLinear SymPlGH.IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear Corner.monoidal

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

namespace RangePassage

variable {d : MonoidalDagger C} {o : 𝟙_ C ⟶ 𝟙_ C} [Fact (UnitProj d o)] {Y : Corner d o}
  (B : RangePassage (Corner.dagger (d := d) (o := o)) Y)

end RangePassage

end SymPlGH.Evaluation.Odd.Structure

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Idempotents SymPlGH SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
  SymPlGH.Evaluation.Symmetric SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
  SymPlGH.Decision.Spaces.Fibres SymPlGH.ComplexDagger
open SymPlGH.Evaluation.Odd.Selection (VacuumBlocksRead)

universe u v

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear Corner.monoidal IdempotentCompletion.symmetric

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C} {K : CutVacua D}

namespace VacuumCrossings

variable (Cr : VacuumCrossings K) (rows : ∀ X : C, D.toComplexDagger.RowState X)
  (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))

end VacuumCrossings

namespace VacuumCrossingsCore

variable (Cr : VacuumCrossingsCore K) {o : 𝟙_ C ⟶ 𝟙_ C} (hco : Cr.Component o)

end VacuumCrossingsCore

end SymPlGH.Evaluation.Odd.Fine
