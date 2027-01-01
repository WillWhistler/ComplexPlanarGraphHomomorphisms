module

public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyStrandPass
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyCarriedTensor
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopySlotTwist
public import SymPlGH.Evaluation.Odd.Record.Cell.CellOldCable
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

/-!
# The passage of the strand of a vacuum lift of the cell through a word carried to the pair of the cell
(Section 15)

Lemma 15.17 (`F_R(X_)` is the direct sum over the position pairs `c` of the transported `X^c`;
at the pair of the cell the transported lift is the lift), Lemma 15.16 (the passage of a lift through
a word is the cable of its passages through the letters), Lemma 13.27 and Section 15.

* `carriedAt_pair₀_strandWord`: **the passage of the strand of the vacuum lift `x` through every word of the cell is
  carried to the pair of the cell** when its passages through the probes and the vacuum lifts are, by induction on the
  word (the wires, the identities and the cable rule at the pair of the cell);
* `copyTransport_heq`, `copyStrandRows_pair₀`, `copyStrandCols_pair₀`, `cellLetterPass_submatrix`,
  `copyLetterPass_pair₀`: **the transported passage of the strand through a word `w` carried to the pair of the cell,
  read on the coordinates of the cell, is the transported passage `cellLetterPass x w` of the cell**;
* `pairSwap`, `pairSwap_slot_*`, `pairSwap_fix_*`, `copyLetterPass_of_ref`: **at a position pair `c` the transported
  passage is the conjugate, by the slot exchange of a reference pair `c'` with `c`, of that at `c'`**, when for each
  sort the two pairs share their slot or neither has the slot of the cell.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.FExtY Notation.FSidesY Notation.FUnitY Notation.FVacY Notation.FRngY
  Notation.FAlphY Notation.FObjY Notation.FFixY Notation.FHutY Notation.FLawY Notation.AlphY Notation.ExtCY_2
  Notation.RngY Notation.CBaseY Notation.LObjY Notation.CTY Notation.FBWY Notation.BWY Notation.FWAY Notation.WAY
  Notation.UcY Notation.FmY Notation.ULY Notation.BTY Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2
  Notation.HutY_2 Notation.StrandY_2

/-- **The slot action exchanging the slots of the position pair `c'` with those of `c`**, sort by sort. -/
def pairSwap (c' c : Fin (Y.M.outerFamily.slotCount Y.O.sort false) ×
    Fin (Y.M.outerFamily.slotCount Y.O.sort true)) : SlotPerm (S.outer.slotCount Y.O.sort) := fun b =>
  match b with
  | false => Equiv.swap c'.1 c.1
  | true => Equiv.swap c'.2 c.2

/-- The slot exchange carries the slot of sort `false` of `c'` to that of `c`. -/
theorem pairSwap_slot_false (c' c : Fin (Y.M.outerFamily.slotCount Y.O.sort false) ×
    Fin (Y.M.outerFamily.slotCount Y.O.sort true)) :
    slotPerm Y.O.sort (pairSwap Y c' c) (Y.M.outerFamily.slotAt Y.O.sort false c'.1) =
      Y.M.outerFamily.slotAt Y.O.sort false c.1 := by
  rw [CodeFamily.slotPerm_slotAt]
  exact congrArg _ (Equiv.swap_apply_left _ _)

/-- The slot exchange carries the slot of sort `true` of `c'` to that of `c`. -/
theorem pairSwap_slot_true (c' c : Fin (Y.M.outerFamily.slotCount Y.O.sort false) ×
    Fin (Y.M.outerFamily.slotCount Y.O.sort true)) :
    slotPerm Y.O.sort (pairSwap Y c' c) (Y.M.outerFamily.slotAt Y.O.sort true c'.2) =
      Y.M.outerFamily.slotAt Y.O.sort true c.2 := by
  rw [CodeFamily.slotPerm_slotAt]
  exact congrArg _ (Equiv.swap_apply_left _ _)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
