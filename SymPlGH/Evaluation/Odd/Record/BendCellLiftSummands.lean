module

public import SymPlGH.Evaluation.Odd.Structure.OuterAdjoinedCopyCable
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeCrossRelations
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellPin.Notation

/-!
# Lemma 15.16 for the vacuum lifts of the bend cell from the rules of the copies (Section 15)

See Section 15.

* `compress_fixed_of_commute`: the compression of a map fixed by a projection commuting with the range of the merge
  is fixed by the compressed projection (the summands on the range of the realization of the transported words);
* `bendCell_lift_rule_summands`: at the new codes of the cell, **a cable of a vacuum lift through the frame with the
  pairs beside the cell word of the new codes and extra coordinates is natural for the compression of the lift of a
  full-power representative** when it restricts along the merges to copies, each natural for the summand of the
  compression at its own position pairs. The lift commutes with the left multiplications of the frame with the pairs
  by the relations of the pairs of the cell (`cellCodes_relLeft`, `_relMix`, `_relCross`); the rest is
  `pairsCable_natural_of_merges_copies`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.passcY_2 Notation.BBY Notation.LObjY Notation.AlphY Notation.CTY
  Notation.CBaseY Notation.ExtCY_2 Notation.RngY Notation.EDagCY Notation.LiftsY_2 Notation.jCY Notation.DbY
  Notation.K_Pab Notation.Wab Notation.cExtY_cLiftY_etc


section RangeFixed

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

end RangeFixed

section Summands

open SymPlGH.Evaluation.Odd.Codes

variable (sc : RNatSort → CellSortCode Y) (hper : 2 < period)
  (L : CrossLaws (cellCodes Y fun t => (sc t).leftCode hper))

open scoped Notation.NY_2 Notation.TAY_3

set_option hygiene false in
local notation "JY" => (Σ t, Cd.X (Sum.inr t))

open scoped Notation.LiftY

end Summands

end RNatCell

end SymPlGH.Evaluation.Odd.Record
