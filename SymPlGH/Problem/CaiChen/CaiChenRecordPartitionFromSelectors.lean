module

public import SymPlGH.Problem.CaiChen.CaiChenRecordPivotEvaluation
public import SymPlGH.Complexity.Structured.FramedListLength

/-!
# The assignment sum from paid record selectors

The arity is a word of physical markers. At arity zero use
the empty entry. Otherwise sum the exact suffix marginals
at the first colour in the fixed domain.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Problem.CaiChen

open SymPlGH SymPlGH.Complexity.Structured PlanarCounting.Statement
open scoped BigOperators

variable {Context : Type} {d : ℕ}
variable (F : ExactFieldPresentation) (contextBits : BitEncoding Context) (fallback : Fin d)
variable (packet : Program (RecordEntryQuery Context d) (EntryRowPacket F.K d)
  (recordEntryQueryBits contextBits) (entryRowPacketBits F d))
variable (entry : Program (RecordEntryQuery Context d) F.K
  (recordEntryQueryBits contextBits) F.toValueCodecPresentation.bitEncoding)

local notation "D" => finBitEncoding d
local notation "A" => listBitEncoding D
local notation "E" => F.toValueCodecPresentation.bitEncoding
local notation "M" => listBitEncoding unitBitEncoding
local notation "I" => prodBitEncoding contextBits M

def recordMarkerTailProgram : Program (List Unit) (List Unit) M M :=
  (projectSecond (optionBitEncoding unitBitEncoding) M).comp
    ((selectEraseFramedList unitBitEncoding).comp
      ((constant M natBitEncoding 0).fanout (Program.identity M)))

private theorem recordMarkerTailProgram_run (markers : List Unit) :
    recordMarkerTailProgram.run markers = markers.tail := by
  change markers.eraseIdx 0 = _
  cases markers <;> rfl

def recordFirstCoordinateProgram : Program ((Context × List Unit) × Fin d) F.K
    (prodBitEncoding I D) E := by
  let source := projectFirst I D
  let base := (projectFirst contextBits M).comp source
  let marks := recordMarkerTailProgram.comp ((projectSecond contextBits M).comp source)
  let colour := (singletonFramedList D).comp (projectSecond I D)
  exact (recordMarginalFromSelectorsProgram F contextBits fallback packet entry).comp
    ((base.fanout colour).fanout marks)

private theorem recordFirstCoordinateProgram_run (input : Context) (markers : List Unit) (c : Fin d) :
    (recordFirstCoordinateProgram F contextBits fallback packet entry).run ((input, markers), c) =
      (recordMarginalFromSelectorsProgram F contextBits fallback packet entry).run ((input, [c]), markers.tail) := by
  change (recordMarginalFromSelectorsProgram F contextBits fallback packet entry).run
    ((input, [c]), recordMarkerTailProgram.run markers) = _
  rw [recordMarkerTailProgram_run]

/-- Compute the assignment sum using the selected row
program and a dynamic entry program over the same source. -/
def recordPartitionFromSelectorsProgram : Program (Context × List Unit) F.K I E := by
  let firstValues := constant I A (List.finRange d)
  let marginals := (retainedWordRow (recordFirstCoordinateProgram F contextBits fallback packet entry)).comp
    ((Program.identity I).fanout firstValues)
  let positive := F.toValueCodecPresentation.fieldListSum.comp marginals
  let code := projectFirst contextBits M
  let empty := entry.comp (code.fanout (constant I A []))
  let count := (lengthFramedList unitBitEncoding).comp (projectSecond contextBits M)
  let isEmpty := lessThan.comp (count.fanout (constant I natBitEncoding 1))
  exact (selectByBool E).comp (isEmpty.fanout (empty.fanout positive))

private theorem recordPositiveSum_run (input : Context) (markers : List Unit) :
    F.toValueCodecPresentation.fieldListSum.run
        ((List.finRange d).map fun c =>
          (recordFirstCoordinateProgram F contextBits fallback packet entry).run ((input, markers), c)) =
      ∑ c : Fin d,
        (recordMarginalFromSelectorsProgram F contextBits fallback packet entry).run
          ((input, [c]), markers.tail) := by
  calc
    _ = ((List.finRange d).map fun c =>
          (recordFirstCoordinateProgram F contextBits fallback packet entry).run ((input, markers), c)).sum :=
      SymPlGH.Statement.Presentation.fieldListSum_run F.toValueCodecPresentation _
    _ = _ := by
      simp only [recordFirstCoordinateProgram_run]
      change ((List.ofFn (fun c : Fin d => c)).map _).sum = _
      rw [List.map_ofFn, List.sum_ofFn]
      rfl

/-- With the sum law, the partition program computes the exact partition. -/
theorem recordPartitionFromSelectorsProgram_exact_of_sumLaw
    (input : Context) (markers : List Unit)
    (sums : IsRecordRowSumLaw (fun a => entry.run (input, a)) (fun pre => packet.run (input, pre))
      markers.length 1) :
    (recordPartitionFromSelectorsProgram F contextBits fallback packet entry).run (input, markers) =
      ∑ assignment : Fin markers.length → Fin d, entry.run (input, List.ofFn assignment) := by
  change (if lessThan.run (markers.length, 1) then entry.run (input, []) else
    F.toValueCodecPresentation.fieldListSum.run
      ((List.finRange d).map fun c =>
        (recordFirstCoordinateProgram F contextBits fallback packet entry).run ((input, markers), c))) = _
  simp only [lessThan_run, decide_eq_true_eq]
  cases markers with
  | nil => simp
  | cons token tail =>
    have positive : ¬ (token :: tail).length < 1 := by simp
    refine (ite_eq_right positive).trans ?_
    refine (recordPositiveSum_run F contextBits fallback packet entry input (token :: tail)).trans ?_
    have each (c : Fin d) :
        (recordMarginalFromSelectorsProgram F contextBits fallback packet entry).run ((input, [c]), tail) =
          suffixMarginal (fun a => entry.run (input, a)) tail.length [c] :=
      recordMarginalFromSelectorsProgram_exact_of_sumLaw F contextBits fallback packet entry input sums
        [c] tail (by simp) (by simp [Nat.add_comm])
    calc
      _ = ∑ c : Fin d, suffixMarginal (fun a => entry.run (input, a)) tail.length [c] :=
        Finset.sum_congr rfl (fun c _ => each c)
      _ = _ := by
        have summed := suffixMarginal_eq_assignmentSum (fun a => entry.run (input, a)) (tail.length + 1) []
        simpa [suffixMarginal] using summed

end SymPlGH.Problem.CaiChen
