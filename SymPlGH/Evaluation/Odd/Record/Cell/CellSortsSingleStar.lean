module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortHBr
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairSingleStar
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeOwnPass
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortsRelations
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The singleton stars of the codes of the cell at the sorts (Lemmas 15.16 and 15.17)

Lemmas 15.16 and 15.17.

* `RNatCell.sorts_ownPass`: the passage `cellOwnPass` of a code at the sorts through the vacuum lift is
  `sortOwnPass` (`ownWireCable_eq_treeCable`);
* `RNatCell.sorts_single_star`: **the singleton star of every code at the sorts at the pair of the cell**, on the
  range of the code, from the realized identities `hreal` of the codes (`sort_hBr`, `cellPair_single_star`);
* `single_star_of_range` (matrix algebra): the singleton star on vectors `Z` on the range of the code (`hRanE`) on
  which the merged relative passage absorbs the projection `P̃` of the bridge (`hRngM`).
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
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker


section RangeStar
variable {T Pp Xc Wu H Cl : Type} [Fintype T] [DecidableEq T] [Fintype Pp] [DecidableEq Pp] [Fintype Xc]
  [DecidableEq Xc] [Fintype Wu] [DecidableEq Wu] [Fintype H] [DecidableEq H]

end RangeStar


namespace RNatCell

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.LObjY Notation.AlphY Notation.CTY Notation.CBaseY Notation.ExtCY_2
  Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.StrandY_2 Notation.BraidedY Notation.FamY
  Notation.EDagY Notation.AWY Notation.RY Notation.HostY Notation.RngY Notation.BWY Notation.EWY Notation.WTY
  Notation.EActY Notation.CRdY Notation.CRY Notation.BXY

variable (hper : 2 < period) (sc : RNatSort → CellSortCode Y) (L : CrossLaws (cellCodes Y (Y.sortsLeft hper sc)))

open scoped Notation.IS Notation.ΨS

set_option hygiene false in
local notation "PS[" t "]" => ((((cellCodes Y (Y.sortsLeft hper sc) t).emb *
  ((cellCodes Y (Y.sortsLeft hper sc) t).emb)ᴴ) ⊗ₖ (1 : Matrix (BXY) (BXY) ℂ)) *
    ((CRY) (𝟙 ((sc t).U ⊗ cellLiftLetter Y x))).submatrix (ΨS[t]) (ΨS[t]))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
