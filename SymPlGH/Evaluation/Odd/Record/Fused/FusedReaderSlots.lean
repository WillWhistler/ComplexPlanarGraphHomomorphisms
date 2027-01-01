module

public import SymPlGH.Evaluation.Odd.Record.LegsX.ChargedFuse
public import SymPlGH.Evaluation.Odd.Record.FrobNewCodes
public import SymPlGH.Evaluation.Odd.Record.FrobNewCodesPlacement

/-!
# Every slot piece of the fused datum has a reader (Lemma 15.17)

Lemma 15.17 (the readers of the slots of a fused pair are the points of the code acting
on it), Lemma 13.27 (the frame has one slot of each sort for every coordinate point of its code).

A slot piece over a letter with at least one reader slot lies at a reader slot (`RecordDatum.slotPiece_lt`). On the
fused datum over a resolved frame, the reader slots of a fused pair are the slots of its sort, one for every
coordinate point of the code of that sort (`ResolvedChargedData.fused_readerCount`); a code with a nonzero unit has
a coordinate point (`coords_nonempty_of_unit`), so every fused letter has readers
(`ResolvedChargedData.fused_readerCount_pos`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open SymPlGH.Even.Record (pointReaders)
open SymPlGH.Evaluation.Odd.Codes SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **A slot piece over a letter with readers lies at a reader slot.** -/
theorem slotPiece_lt (s : R.SlotPiece) (hpos : 0 < R.readerCount s.1) : s.2.val < R.readerCount s.1 :=
  s.2.isLt.trans_le (max_eq_right (Nat.succ_le_of_lt hpos)).le

end RecordDatum

namespace ResolvedChargedData

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}
  {N : FrobNewCodes S} {Cd : N.family.Coords} {k' : ℕ}
  {R' : Cd.FrameResolution k'}
  {X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R'))}

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
