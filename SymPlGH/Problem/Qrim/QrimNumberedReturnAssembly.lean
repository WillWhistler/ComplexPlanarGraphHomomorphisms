module

public import SymPlGH.Problem.Qrim.QrimVertexAddresses
public import SymPlGH.Complexity.Structured.FramedListEnumerate

/-!
# Print the paid clipped body and the two crossing mouths

The old occurrence index determines its four actual row cuts.
Uncut occurrences retain their original rows, including their
labels. A cut return keeps its middle R entry between the two
printed normalized P attachments.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.Complexity.Structured

abbrev N_qrimNumberedReturnAssembly := natBitEncoding
abbrev Ends_qrimNumberedReturnAssembly := prodBitEncoding N_qrimNumberedReturnAssembly N_qrimNumberedReturnAssembly
abbrev QrimNumberedReturnAssembly.Word := listBitEncoding N_qrimNumberedReturnAssembly
open QrimNumberedReturnAssembly

abbrev QrimBinaryOccurrence := ℕ × ℕ × ℕ
abbrev qrimBinaryOccurrenceBits : BitEncoding QrimBinaryOccurrence := prodBitEncoding N_qrimNumberedReturnAssembly Ends_qrimNumberedReturnAssembly
abbrev BinaryRows := listBitEncoding qrimBinaryOccurrenceBits
abbrev Indexed_qrimNumberedReturnAssembly := prodBitEncoding N_qrimNumberedReturnAssembly qrimBinaryOccurrenceBits
abbrev One_qrimNumberedReturnAssembly := prodBitEncoding qrimRowCutAddressesBits Indexed_qrimNumberedReturnAssembly

/-- Keep the original occurrence or emit its three retained pieces. -/
def qrimClippedOccurrenceProgram (paidP : ℕ) :
    Program ((ℕ × List ℕ) × (ℕ × QrimBinaryOccurrence)) (List QrimBinaryOccurrence)
      One_qrimNumberedReturnAssembly BinaryRows := by
  let layout := projectFirst qrimRowCutAddressesBits Indexed_qrimNumberedReturnAssembly
  let cell := projectSecond qrimRowCutAddressesBits Indexed_qrimNumberedReturnAssembly
  let edge := (projectFirst N_qrimNumberedReturnAssembly qrimBinaryOccurrenceBits).comp cell
  let old := (projectSecond N_qrimNumberedReturnAssembly qrimBinaryOccurrenceBits).comp cell
  let boundary := (projectSecond N_qrimNumberedReturnAssembly Ends_qrimNumberedReturnAssembly).comp old
  let u := (projectFirst N_qrimNumberedReturnAssembly Ends_qrimNumberedReturnAssembly).comp old
  let v := (projectFirst N_qrimNumberedReturnAssembly N_qrimNumberedReturnAssembly).comp boundary
  let R := (projectSecond N_qrimNumberedReturnAssembly N_qrimNumberedReturnAssembly).comp boundary
  let roster := (projectSecond N_qrimNumberedReturnAssembly Word).comp layout
  let position := (firstIndexFramedList N_qrimNumberedReturnAssembly).comp (edge.fanout roster)
  let count := (lengthFramedList N_qrimNumberedReturnAssembly).comp roster
  let active := lessThan.comp (position.fanout count)
  let cut (slot : ℕ) := qrimNumberedRowCutProgram.comp (layout.fanout (edge.fanout (constant One_qrimNumberedReturnAssembly N_qrimNumberedReturnAssembly slot)))
  let P := constant One_qrimNumberedReturnAssembly N_qrimNumberedReturnAssembly paidP
  let start := u.fanout ((cut 0).fanout P)
  let middle := (cut 1).fanout ((cut 2).fanout R)
  let finish := (cut 3).fanout (v.fanout P)
  let singleton := singletonFramedList qrimBinaryOccurrenceBits
  let prepend := consFramedList qrimBinaryOccurrenceBits
  let full := prepend.comp (start.fanout (prepend.comp (middle.fanout (singleton.comp finish))))
  exact (selectByBool BinaryRows).comp (active.fanout (full.fanout (singleton.comp old)))

theorem qrimClippedOccurrenceProgram_run (paidP : ℕ) (layout : ℕ × List ℕ)
    (edge : ℕ) (old : QrimBinaryOccurrence) :
    (qrimClippedOccurrenceProgram paidP).run (layout,edge,old) =
      if edge ∈ layout.2 then
        [(old.1,qrimNumberedRowCut layout edge 0,paidP),
          (qrimNumberedRowCut layout edge 1,qrimNumberedRowCut layout edge 2,old.2.2),
          (qrimNumberedRowCut layout edge 3,old.2.1,paidP)]
      else [old] := by
  simp [qrimClippedOccurrenceProgram,qrimNumberedRowCutProgram_run,List.idxOf_lt_length_iff]

/-- Apply the clipping at the actual numeric edge occurrence address.
Parallel occurrences and self-returns keep their distinct indices. -/
def qrimClippedOccurrencesProgram (paidP : ℕ) :
    Program ((ℕ × List ℕ) × List QrimBinaryOccurrence) (List QrimBinaryOccurrence)
      (prodBitEncoding qrimRowCutAddressesBits BinaryRows) BinaryRows := by
  let old := projectSecond qrimRowCutAddressesBits BinaryRows
  let positions := (enumerateFramedList qrimBinaryOccurrenceBits).comp old
  let layout := projectFirst qrimRowCutAddressesBits BinaryRows
  let pieces := (retainedWordRow (qrimClippedOccurrenceProgram paidP)).comp (layout.fanout positions)
  exact (flattenFramedList qrimBinaryOccurrenceBits).comp pieces

theorem qrimClippedOccurrencesProgram_run (paidP : ℕ) (layout : ℕ × List ℕ)
    (edges : List QrimBinaryOccurrence) :
    (qrimClippedOccurrencesProgram paidP).run (layout,edges) =
      (edges.mapIdx (fun e old => (qrimClippedOccurrenceProgram paidP).run (layout,e,old))).flatten := by
  simp only [qrimClippedOccurrencesProgram,Program.comp_run,flattenFramedList_run,
    Program.fanout_run,projectFirst_run,projectSecond_run,retainedWordRow_run,enumerateFramedList_run]
  simp only [List.mapIdx_eq_zipIdx_map,List.map_map]
  rfl

abbrev QrimCouponLayout :=
  (ℕ × List QrimPrivateWireSite) × (ℕ × List ℕ)

abbrev qrimCouponLayoutBits :=
  prodBitEncoding qrimColumnAddressesBits qrimRowCutAddressesBits

abbrev CouponInput := prodBitEncoding qrimCouponLayoutBits N_qrimNumberedReturnAssembly

/-- Literal port order of the actual paid Q,P,Q,P coupon.
The P source at port 3 precedes its mate at port 1 on the original
return, while the upper Q pin stays at port 2. -/
def qrimNumberedCrossingPortsProgram :
    Program (QrimCouponLayout × ℕ) (List ℕ) CouponInput Word := by
  let layout := projectFirst qrimCouponLayoutBits N_qrimNumberedReturnAssembly
  let col := (projectFirst qrimColumnAddressesBits qrimRowCutAddressesBits).comp layout
  let cuts := (projectSecond qrimColumnAddressesBits qrimRowCutAddressesBits).comp layout
  let d := projectSecond qrimCouponLayoutBits N_qrimNumberedReturnAssembly
  let e := divTwo.comp d
  let atSource := parity.comp d
  let atSlot (a b : ℕ) :=
    (selectByBool N_qrimNumberedReturnAssembly).comp (atSource.fanout ((constant CouponInput N_qrimNumberedReturnAssembly a).fanout (constant CouponInput N_qrimNumberedReturnAssembly b)))
  let before := qrimNumberedRowCutProgram.comp (cuts.fanout (e.fanout (atSlot 0 2)))
  let after := qrimNumberedRowCutProgram.comp (cuts.fanout (e.fanout (atSlot 1 3)))
  let qPort (upper : Bool) :=
    let side := constant CouponInput boolBitEncoding upper
    let coupon := (constant CouponInput boolBitEncoding true).fanout (d.fanout side)
    let name := (sumInr N_qrimNumberedReturnAssembly qrimPrivateSiteBits).comp coupon
    qrimColumnAddressProgram.comp (col.fanout name)
  let prepend := consFramedList N_qrimNumberedReturnAssembly
  let tail := (singletonFramedList N_qrimNumberedReturnAssembly).comp before
  let bothP := prepend.comp ((qPort true).fanout tail)
  let upper := prepend.comp (after.fanout bothP)
  exact prepend.comp ((qPort false).fanout upper)

theorem qrimNumberedCrossingPortsProgram_run (layout : QrimCouponLayout) (dart : ℕ) :
    qrimNumberedCrossingPortsProgram.run (layout,dart) =
      [qrimColumnAddress layout.1 (.inr (true,dart,false)),
        qrimNumberedRowCut layout.2 (dart/2) (if dart%2 = 1 then 1 else 3),
        qrimColumnAddress layout.1 (.inr (true,dart,true)),
        qrimNumberedRowCut layout.2 (dart/2) (if dart%2 = 1 then 0 else 2)] := by
  simp [qrimNumberedCrossingPortsProgram,qrimNumberedRowCutProgram_run,qrimColumnAddressProgram_run,sumInr]

end SymPlGH.TwoSorted
