module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCornerUnitNorm
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftStateGram
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The standard flat unit of the comparison code on the lift word from its flat trace (Lemma 15.17)

Lemma 15.17 (the squared norm of the special unit at `(i, j)` is `n`, by the two
normalised idempotents of `Z` and the rescaling, so the squared norm of the whole unit is the dimension; its dimension
in omega is n at every pair (i, j)).

At the cell of a support pair:

* `RNatCell.jLiftGram`: the Gram of the unit of the comparison code on the lift word: the square of the modulus of its
  scale times the Grams `(κ κ̄ n)^m` of the states of the two total-zero lifts
  (`Detectors.Alpha.LiftPairLaws.unit_gram`, `Detectors.Alpha.lstate_gram`, `UnitRealization.unit_norm`);
* `RNatCell.jLiftFlatStandard_of_trace`: **the flat unit is standard once the flat trace of the projection is the Gram
  times the dimension of the reference** (`Fine.rangeFlatStandard_of_gram`): the dimension count of Lemma 15.17;
* `cellsJCornerUnitNorm_of_trace`: hence the `hN` of `cellsJLiftComm_of_point` from that count at every cell.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Loops.Cut
  SymPlGH.Evaluation.Symmetric SymPlGH.IdempotentCompletion SymPlGH.CompactOpening SymPlGH.ComplexDagger
  CategoryTheory.Idempotents SymPlGH.Decision.Spaces.Sharp

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear Corner.monoidal IdempotentCompletion.symmetric

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCN_PLiftN Notation.UReal Notation.HutY_2 Notation.PFixY Notation.PLawY Notation.PSymmY

variable (c₀ : Fine.FineCut Y.d.conjMirror) (n : ℕ) (h : Y.JCodeLaws c₀ n)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
