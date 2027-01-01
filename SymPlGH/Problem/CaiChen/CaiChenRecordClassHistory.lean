module

public import SymPlGH.Problem.CaiChen.CaiChenRecordPartitionFromSelectors
public import SymPlGH.Problem.CaiChen.CaiChenTerminalRecordRayTable
public import SymPlGH.Problem.CaiChen.CaiChenHigherClassPacketCanonicalSelector

/-!
# Reading exact lower marginals from stored higher classes

The history starts with the terminal classes and then stores one
class family per removed coordinate. A query uses its prefix length
to address the corresponding family. The pivot evaluator visits
only classes already printed above its current split.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Problem.CaiChen

open SymPlGH.Core SymPlGH.Statement SymPlGH.Complexity.Structured PlanarCounting.Statement
open scoped BigOperators

/-- A record class history: the split-local class entries at each depth. -/
abbrev RecordClassHistory (F : ExactFieldPresentation) (d : ℕ) :=
  List (List (SplitLocalClassEntry (F.toMatrixValuePresentation d)))

/-- The bit encoding of `RecordClassHistory F d`. -/
abbrev recordClassHistoryBits (F : ExactFieldPresentation) (d : ℕ) :
    BitEncoding (RecordClassHistory F d) :=
  listBitEncoding (listBitEncoding (splitLocalClassEntryEncoding (F.toMatrixValuePresentation d)))

/-- A context with markers and a record class history. -/
abbrev RecordHistoryContext (Context : Type) (F : ExactFieldPresentation) (d : ℕ) :=
  (Context × List Unit) × RecordClassHistory F d

/-- The bit encoding of `RecordHistoryContext Context F d`. -/
abbrev recordHistoryContextBits {Context : Type} (contextBits : BitEncoding Context)
    (F : ExactFieldPresentation) (d : ℕ) : BitEncoding (RecordHistoryContext Context F d) :=
  prodBitEncoding (prodBitEncoding contextBits (listBitEncoding unitBitEncoding)) (recordClassHistoryBits F d)

variable {Context : Type} {d : ℕ}
variable (F : ExactFieldPresentation) (contextBits : BitEncoding Context)
variable (fallback : Fin d) (operation : Fin d → Fin d → Fin d → Fin d)
variable (entry : Program (RecordEntryQuery Context d) F.K
  (recordEntryQueryBits contextBits) F.toValueCodecPresentation.bitEncoding)

local notation "P" => F.toMatrixValuePresentation d
local notation "Q" => recordEntryQueryBits (d := d) contextBits
local notation "E" => F.toValueCodecPresentation.bitEncoding
local notation "Word" => listBitEncoding (finBitEncoding d)
local notation "Markers" => listBitEncoding unitBitEncoding
local notation "Base" => prodBitEncoding contextBits Markers
local notation "History" => recordClassHistoryBits F d
local notation "Source" => recordHistoryContextBits contextBits F d
local notation "Query" => recordEntryQueryBits (d := d) Source
local notation "Entries" => listBitEncoding (splitLocalClassEntryEncoding P)

/-- A stored family gives the canonical packet at its registered suffix
depth. The length condition keeps the unused empty prefix outside the
history. -/
def IsExactRecordClassHistory (source : RecordHistoryContext Context F d) : Prop :=
  source.2.length ≤ source.1.2.length - 1 ∧
    ∀ (suffix : ℕ) (prior : suffix < source.2.length) (pre : List (Fin d)),
      pre.length + suffix + 1 = source.1.2.length →
      (higherClassNormalizedPacketSelectorProgram P fallback operation).run (pre, source.2[suffix]) =
        (normalizedFieldRowPacketProgram P fallback).run
          (List.ofFn (fun c : Fin d =>
            suffixMarginal (fun assignment => entry.run (source.1.1, assignment)) suffix (pre ++ [c])))

/-- Read the class family at the suffix depth determined by the
requested prefix and the physical arity markers. -/
def recordClassHistorySelectorProgram :
    Program (RecordEntryQuery (RecordHistoryContext Context F d) d)
      (EntryRowPacket F.K d) Query (entryRowPacketBits F d) := by
  let source := projectFirst Source Word
  let base := projectFirst Base History
  let markers := (projectSecond contextBits Markers).comp (base.comp source)
  let pre := projectSecond Source Word
  let arity := (lengthFramedList unitBitEncoding).comp markers
  let preNext := successor.comp ((lengthFramedList (finBitEncoding d)).comp pre)
  let offset := subtract.comp (arity.fanout preNext)
  let chosen := (selectFramedListGetD Entries []).comp
    (offset.fanout ((projectSecond Base History).comp source))
  exact (higherClassNormalizedPacketSelectorProgram P fallback operation).comp (pre.fanout chosen)

/-- The class history selector computes the higher class of the prefix. -/
theorem recordClassHistorySelectorProgram_run (source : RecordHistoryContext Context F d)
    (pre : List (Fin d)) :
    (recordClassHistorySelectorProgram F contextBits fallback operation).run (source, pre) =
      (higherClassNormalizedPacketSelectorProgram P fallback operation).run
        (pre, source.2.getD (source.1.2.length - (pre.length + 1)) []) := by
  simp only [recordClassHistorySelectorProgram, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, lengthFramedList_run, successor_run, subtract_run, selectFramedListGetD_run]
  rfl

/-- Lift the original entry reader through the retained history context. -/
def recordEntryWithClassHistoryProgram :
    Program (RecordEntryQuery (RecordHistoryContext Context F d) d) F.K Query E := by
  let source := projectFirst Source Word
  let base := (projectFirst Base History).comp source
  let context := (projectFirst contextBits Markers).comp base
  exact entry.comp (context.fanout (projectSecond Source Word))

/-- The record entry program with class history evaluates `entry` on the context and the
    assignment, ignoring the history. -/
@[simp] theorem recordEntryWithClassHistoryProgram_run (source : RecordHistoryContext Context F d)
    (assignment : List (Fin d)) :
    (recordEntryWithClassHistoryProgram F contextBits entry).run (source, assignment) =
      entry.run (source.1.1, assignment) := rfl

private theorem normalizedRecordRowPacket_sum_eq
    {d : ℕ} (field : ExactFieldPresentation) (fallback : Fin d) (row : Fin d → field.K) :
    (∑ c : Fin d, row c) =
      recordPacketSum row
        ((normalizedFieldRowPacketProgram (field.toMatrixValuePresentation d) fallback).run (List.ofFn row)) := by
  by_cases live : row = 0
  · rw [(normalizedFieldRowPacketProgram_none_iff_zero (field.toMatrixValuePresentation d)
      fallback row).mpr live]
    change (∑ c : Fin d, row c) = 0
    simp [live]
  · obtain ⟨pivot, packet, _, _, factor⟩ := normalizedFieldRowPacketProgram_nonzero
      (field.toMatrixValuePresentation d) fallback row live
    let normal : Fin d → field.K := fun c => (row pivot)⁻¹ * row c
    have printed : (normalizedFieldRowPacketProgram (field.toMatrixValuePresentation d) fallback).run
      (List.ofFn row) = some (pivot, List.ofFn normal) := packet
    rw [printed]
    change (∑ c : Fin d, row c) = row pivot * (List.ofFn normal).sum
    rw [List.sum_ofFn, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun c _ => factor c)

/-- The stored class history supplies the local sum law throughout
the portion of the prefix tree visited by the current sweep. -/
theorem IsExactRecordClassHistory.sum_law (source : RecordHistoryContext Context F d)
    (valid : IsExactRecordClassHistory F contextBits fallback operation entry source) :
    IsRecordRowSumLaw
      (fun a => (recordEntryWithClassHistoryProgram F contextBits entry).run (source, a))
      (fun pre => (recordClassHistorySelectorProgram F contextBits fallback operation).run (source, pre))
      source.1.2.length (source.1.2.length - source.2.length) := by
  intro pre suffix large aligned
  simp only [recordEntryWithClassHistoryProgram_run, recordClassHistorySelectorProgram_run]
  have saved : suffix < source.2.length := by omega
  have offset : source.1.2.length - (pre.length + 1) = suffix := by omega
  rw [offset, List.getD_eq_getElem _ _ saved]
  rw [valid.2 suffix saved pre aligned]
  rw [suffixMarginal]
  exact normalizedRecordRowPacket_sum_eq F fallback
    (fun c : Fin d => suffixMarginal (fun a => entry.run (source.1.1, a)) suffix (pre ++ [c]))

/-- Evaluate one entry of the active marginal using the stored
higher class families for exactly as many suffix steps as exist. -/
def recordMarginalWithClassHistoryProgram :
    Program (RecordEntryQuery (RecordHistoryContext Context F d) d) F.K Query E := by
  let context := projectFirst Source Word
  let stack := (projectSecond Base History).comp context
  let steps := (mapFramedList (constant Entries unitBitEncoding ())).comp stack
  let evaluate := recordMarginalFromSelectorsProgram F Source fallback
    (recordClassHistorySelectorProgram F contextBits fallback operation)
    (recordEntryWithClassHistoryProgram F contextBits entry)
  exact evaluate.comp ((Program.identity Query).fanout steps)

/-- The marginal with class history is the marginal. -/
theorem recordMarginalWithClassHistoryProgram_exact
    (source : RecordHistoryContext Context F d)
    (valid : IsExactRecordClassHistory F contextBits fallback operation entry source)
    (pre : List (Fin d)) (aligned : pre.length + source.2.length = source.1.2.length) :
    (recordMarginalWithClassHistoryProgram F contextBits fallback operation entry).run (source, pre) =
      suffixMarginal (fun a => entry.run (source.1.1, a)) source.2.length pre := by
  let steps := source.2.map (fun _ => ())
  change (recordMarginalFromSelectorsProgram F Source fallback
    (recordClassHistorySelectorProgram F contextBits fallback operation)
    (recordEntryWithClassHistoryProgram F contextBits entry)).run ((source, pre), steps) = _
  have sameLength : steps.length = source.2.length := List.length_map _
  have exact := recordMarginalFromSelectorsProgram_exact_of_sumLaw F Source fallback
    (recordClassHistorySelectorProgram F contextBits fallback operation)
    (recordEntryWithClassHistoryProgram F contextBits entry)
    source (IsExactRecordClassHistory.sum_law F contextBits fallback operation entry source valid)
    pre steps (by omega) (by omega)
  simpa only [recordEntryWithClassHistoryProgram_run, sameLength] using exact

/-- The row writer reads the active marginal once for each colour.
At an empty history, these reads are original entries. -/
def recordRowWithClassHistoryProgram :
    Program (RecordEntryQuery (RecordHistoryContext Context F d) d) (List F.K)
      Query (listBitEncoding E) :=
  terminalRecordRowProgram F Source (recordMarginalWithClassHistoryProgram F contextBits fallback operation entry)

/-- For an exact class history and an aligned prefix, the record row program returns the suffix
    marginals of the entry at `pre` extended by each colour. -/
theorem recordRowWithClassHistoryProgram_exact
    (source : RecordHistoryContext Context F d)
    (valid : IsExactRecordClassHistory F contextBits fallback operation entry source)
    (pre : List (Fin d)) (aligned : pre.length + 1 + source.2.length = source.1.2.length) :
    (recordRowWithClassHistoryProgram F contextBits fallback operation entry).run (source, pre) =
      List.ofFn (fun c : Fin d =>
        suffixMarginal (fun a => entry.run (source.1.1, a)) source.2.length (pre ++ [c])) := by
  rw [recordRowWithClassHistoryProgram, terminalRecordRowProgram_run]
  apply congrArg List.ofFn
  funext c
  exact recordMarginalWithClassHistoryProgram_exact F contextBits fallback operation entry source valid
    (pre ++ [c]) (by simpa using aligned)

end SymPlGH.Problem.CaiChen
