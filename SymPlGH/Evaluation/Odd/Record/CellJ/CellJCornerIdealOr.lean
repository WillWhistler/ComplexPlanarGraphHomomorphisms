module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCornerNorm
public import SymPlGH.Evaluation.Odd.Structure.CornerDiagonalIdeal
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# Braided commutativity of the corners of the comparison code from a diagonal ideal or a zero unit (Lemma 15.17)

Lemma 15.17 (a component of the unit
meets the comparison code only through the pairs it acts on).

At a simple-unit corner the algebra of the comparison code either has zero unit, and is then braided commutative
(`FrobeniusAlgebra.braided_comm_of_unit_eq_zero`), or carries a diagonal ideal, and then with the standard norm it
carries corner block data and is braided commutative.

* `RNatCell.JCornerIdealOr`: at every simple-unit corner the unit of the algebra of the comparison code is zero or the
  algebra has a diagonal ideal;
* `RNatCell.JCornerUnitNorm`: the standard norm at every simple-unit corner; `RNatCell.jCornerUnitNorm_of_gradeData`:
  from the grade data;
* `RNatCell.jCornerDataAt_of`: the standard norm and a diagonal ideal at one corner give corner block data there;
* `RNatCell.jCornersComm_of_idealOr`: **the standard norm and `JCornerIdealOr` give braided commutative corners.**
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.CompactOpening SymPlGH.IdempotentCompletion CategoryTheory.Idempotents

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear Corner.monoidal SymPlGH.IdempotentCompletion.symmetric

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.UReal Notation.PLiftY Notation.HutY_2 Notation.PFixY Notation.PLawY
  Notation.PSymmY

variable (c₀ : Fine.FineCut Y.d.conjMirror) (n : ℕ) (h : Y.JCodeLaws c₀ n)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
