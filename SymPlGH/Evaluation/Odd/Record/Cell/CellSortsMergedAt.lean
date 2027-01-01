module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortsLiftNatPair
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyStrandBase
public import SymPlGH.Evaluation.Odd.Structure.OuterStepSlotTwist
public import SymPlGH.Evaluation.Odd.Fine.MergedColsTwist
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The merged relative passage and the merged code of a code at the sorts at every position pair (Lemma 15.17)

Lemma 15.17 (the merges made one pair at a time), Lemma 13.27 (the slot actions).

At a position pair `d` the step merge is the `α`-conjugate of the step merge at the pair of the cell, `α` of the slot
exchange carrying the pair of the cell to `d` (`stepOne_slotTwist`). The relative passage of the code and the
inclusion of the code live off the old regular coordinate, so the merged identities at the pair of the cell move to
`d` with the transported host cable conjugated by `α`; the host cable has a bare spectator, with no inclusion of the
lift.

* `RNatCell.sorts_mergedRel_at`: **the relative passage of the lift through a code at the sorts, merged at `d`, is
  the `α`-conjugate of the transport of its host cable after the merged inclusion of the code at `d`**
  (`sorts_mergedRel_pair`, `Fine.mergedFactor_of_conj`).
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
open SymPlGH.OrderedCoordinateMatrix (ofEquiv)

namespace RNatCell

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.LObjY Notation.AlphY Notation.CTY Notation.CBaseY Notation.ExtCY_2
  Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.StrandY_2 Notation.BraidedY Notation.FamY
  Notation.EDagY Notation.AWY Notation.RY Notation.HostY Notation.RngY Notation.BWY Notation.EWY Notation.WTY
  Notation.EActY Notation.CRdY Notation.CRY


variable (hper : 2 < period) (sc : RNatSort → CellSortCode Y) (L : CrossLaws (cellCodes Y (Y.sortsLeft hper sc)))

open scoped Notation.BXY Notation.IS

set_option hygiene false in
local notation "QT[" t "]" => (show Matrix (BXY × IS[t]) (IS[t] × BXY) ℂ from cellOwnPass Y (fun t => (sc t).K)
  (fun t => (sc t).Pw) hper (fun t => (sc t).Hd) L (cellLiftLetter Y x) t)

open scoped Notation.QS_EmS_etc Notation.WuS Notation.ΨS Notation.LtS Notation.AD

end RNatCell

end SymPlGH.Evaluation.Odd.Record
