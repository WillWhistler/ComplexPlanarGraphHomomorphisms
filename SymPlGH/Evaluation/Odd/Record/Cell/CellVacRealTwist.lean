module

public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyCarried
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamVacRealTwistL
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamVacRealTwistR
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation

/-!
# The realized vacuum lifts of the shores of a position pair under its slot exchange (Lemma 13.27 and Section 15)

Lemmas 13.27 and 15.16.

The slot exchange of a position pair carries the slots of the cell to those of the pair, so the slot action at the
vacuum lifts of the shores (`famVacRealTwistL`, `famVacRealTwistR`) gives the premise `VacRealTwist` of the
transport of the vacuum lifts at every shore of the pair (`vacRealTwist_exch`).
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
  Notation.UcY Notation.FmY

/-- **The realized vacuum lifts of the shores of the cell and of a position pair are intertwined by the slot exchange
of the pair** (Lemma 13.27 and Section 15): the premise `VacRealTwist` at the shores of each side. -/
theorem vacRealTwist_exch (c : Fin (Y.M.outerFamily.slotCount Y.O.sort false) ×
    Fin (Y.M.outerFamily.slotCount Y.O.sort true)) (b : Bool) :
    VacRealTwist Y (cellExch Y c) (cellShoreF Y (cellPair₀ Y) b) (cellShoreF Y c b) := by
  cases b
  · exact famVacRealTwistL Y.M Y.xfer Y.d Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL)
      (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv)
      (cpass_whole Y.O.res Y.M.AL)
      (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep
      Y.roots Y.hw (copy_hVV Y) (cellPair₀ Y) (cellExch Y c)
      Y.lastSlotR c.2 (cellExch_slotR Y c) _ _ (cellShoreF_false Y (cellPair₀ Y)) (cellShoreF_false Y c)
  · exact famVacRealTwistR Y.M Y.xfer Y.d Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL)
      (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv)
      (cpass_whole Y.O.res Y.M.AL)
      (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep
      Y.roots Y.hw (copy_hVV Y) (cellPair₀ Y) (cellExch Y c)
      Y.lastSlotL c.1 (cellExch_slotL Y c) _ _ (cellShoreF_true Y (cellPair₀ Y)) (cellShoreF_true Y c)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
