module

public import SymPlGH.Problem.CaiChen.CaiChenRecordDescentFold

/-!
# Exact evaluation from record entries and a support witness

The physical witness is projected at the terminal split. The
bounded descent prints one class history, then the original entry
reader and the stored selectors compute the assignment sum.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Problem.CaiChen

open SymPlGH.Core SymPlGH.Statement SymPlGH.Complexity.Structured PlanarCounting.Statement

variable {Context : Type} {d : ℕ}
variable (F : ExactFieldPresentation) (contextBits : BitEncoding Context)
variable (fallback : Fin d) (operation : Fin d → Fin d → Fin d → Fin d)
variable (entry : Program (RecordEntryQuery Context d) F.K
  (recordEntryQueryBits contextBits) F.toValueCodecPresentation.bitEncoding)
variable (arity : Context → ℕ)
variable (malTsev : IsMalTsev operation)
variable (structureData : RecordMarginalStructure F contextBits operation entry arity)
variable (defaultContext : Context)
variable {heightC heightE : ℕ}
variable (height : RecordMarginalBitHeight F contextBits entry arity heightC heightE)

local notation "Evidence" => IsRecordSupportSource F contextBits entry arity
local notation "FullFrame" => physicalTypeSearchSourceEncoding d
local notation "FullSource" => entryRaySourceBits contextBits d
local notation "Input" => BitEncoding.restrict FullSource Evidence
local notation "Markers" => listBitEncoding unitBitEncoding
local notation "Host" => recordHistoryContextBits contextBits F d
local notation "RawBits" => entryRaySourceBits Host d
local notation "StageBits" => recordDescentStateBits F contextBits fallback operation entry arity
local notation "E" => F.toValueCodecPresentation.bitEncoding
local notation "selector" => recordClassHistorySelectorProgram F contextBits fallback operation
local notation "original" => recordEntryWithClassHistoryProgram F contextBits entry

def certifiedRecordDescentInitialProgram :
    Program {source : EntryRaySource Context d // IsRecordSupportSource F contextBits entry arity source}
      (RecordDescentState F contextBits fallback operation entry arity) Input StageBits :=
  ((recordDescentInitialProgram (d := d) F contextBits).restrictInput).certifyOutput
    (fun source => recordDescentInitialProgram_valid F contextBits fallback operation entry arity
      structureData source.val source.property)

/-- Build all proper-prefix class families from the initial support
witness. The physical round count comes from the source markers. -/
def recordDescentCompleteProgram :
    Program {source : EntryRaySource Context d // IsRecordSupportSource F contextBits entry arity source}
      (RecordDescentState F contextBits fallback operation entry arity) Input StageBits := by
  let initial := certifiedRecordDescentInitialProgram F contextBits fallback operation entry arity structureData
  let ambient : Program _ _ Input FullFrame := (projectSecond contextBits FullFrame).restrictInput
  let markers := (projectFirst Markers (listBitEncoding (listBitEncoding (finBitEncoding d)))).comp ambient
  let rounds := (dropLastFramedList unitBitEncoding).comp markers
  exact (recordDescentFoldProgram F contextBits fallback operation entry arity malTsev structureData
    defaultContext height).comp (initial.fanout rounds)

/-- A completed descent keeps the base of the source and has a class history one shorter than the
    number of markers. -/
theorem recordDescentCompleteProgram_correct
    (source : {source : EntryRaySource Context d // IsRecordSupportSource F contextBits entry arity source}) :
    let finished := (recordDescentCompleteProgram F contextBits fallback operation entry arity
      malTsev structureData defaultContext height).run source
    finished.val.1.1 = (source.val.1, source.val.2.1) ∧
      finished.val.1.2.length = source.val.2.1.length - 1 := by
  let initial := (certifiedRecordDescentInitialProgram F contextBits fallback operation entry arity
    structureData).run source
  change let finished := (recordDescentFoldProgram F contextBits fallback operation entry arity
      malTsev structureData defaultContext height).run (initial, (dropLastFramedList unitBitEncoding).run source.val.2.1)
    finished.val.1.1 = (source.val.1, source.val.2.1) ∧
      finished.val.1.2.length = source.val.2.1.length - 1
  rw [recordDescentFoldProgram_run]
  have ready := recordDescent_stateAfter_progress F contextBits fallback operation entry arity
    malTsev structureData defaultContext initial ((dropLastFramedList unitBitEncoding).run source.val.2.1)
  have initialPhysical : initial.val = (recordDescentInitialProgram F contextBits).run source.val := rfl
  have initialHost : initial.val.1 = ((source.val.1, source.val.2.1), []) := by
    rw [initialPhysical, recordDescentInitialProgram_run]
  refine ⟨ready.1.trans (congrArg Prod.fst initialHost), ?_⟩
  rw [ready.2, initialHost, dropLastFramedList_run, List.length_dropLast, List.length_nil,
    Nat.zero_add, min_self]

/-- The exact sum from a physical full-assignment support witness
and a paid entry reader over a fixed number field. -/
def recordWitnessEvaluatorProgram :
    Program {source : EntryRaySource Context d // IsRecordSupportSource F contextBits entry arity source}
      F.K Input E := by
  let complete := recordDescentCompleteProgram F contextBits fallback operation entry arity
    malTsev structureData defaultContext height
  let history := ((projectFirst Host FullFrame).restrictInput
    (predicate := IsRecordDescentState F contextBits fallback operation entry arity)).comp complete
  let ambient : Program _ _ Input FullFrame := (projectSecond contextBits FullFrame).restrictInput
  let markers := (projectFirst Markers (listBitEncoding (listBitEncoding (finBitEncoding d)))).comp ambient
  exact (recordPartitionFromSelectorsProgram F Host fallback selector original).comp
    (history.fanout markers)

/-- The witness evaluator computes the sum of the entry over assignments. -/
theorem recordWitnessEvaluatorProgram_exact
    (source : {source : EntryRaySource Context d // IsRecordSupportSource F contextBits entry arity source}) :
    (recordWitnessEvaluatorProgram F contextBits fallback operation entry arity malTsev structureData defaultContext
      height).run source =
      ∑ assignment : Fin source.val.2.1.length → Fin d, entry.run (source.val.1, List.ofFn assignment) := by
  let finished := (recordDescentCompleteProgram F contextBits fallback operation entry arity
    malTsev structureData defaultContext height).run source
  obtain ⟨base, complete⟩ := recordDescentCompleteProgram_correct F contextBits fallback operation entry arity
    malTsev structureData defaultContext height source
  have marks := congrArg (fun baseSource : Context × List Unit => baseSource.2.length) base
  have input := congrArg Prod.fst base
  let history := finished.val.1
  have sums := IsExactRecordClassHistory.sum_law F contextBits fallback operation entry
    history finished.property.history
  have stepEnough : history.1.2.length - history.2.length ≤ 1 := by
    change history.1.2.length = source.val.2.1.length at marks
    change history.2.length = source.val.2.1.length - 1 at complete
    omega
  have exact : IsRecordRowSumLaw (fun a => (original).run (history, a))
      (fun pre => (selector).run (history, pre)) source.val.2.1.length 1 := by
    intro pre suffix positive aligned
    exact sums pre suffix (stepEnough.trans positive) (aligned.trans marks.symm)
  change (recordPartitionFromSelectorsProgram F Host fallback selector original).run (history, source.val.2.1) = _
  rw [recordPartitionFromSelectorsProgram_exact_of_sumLaw F Host fallback selector original
    history source.val.2.1 exact]
  simp only [recordEntryWithClassHistoryProgram_run]
  have baseEq : history.1.1 = source.val.1 := input
  rw [baseEq]

/-- The witness producer can be paid by a separate program over the
original record context. Its certificate is erased before running
the evaluator. -/
def recordEntryWitnessEvaluatorProgram
    (witness : Program Context (List Unit × List (List (Fin d))) contextBits FullFrame)
    (sound : ∀ source, IsRecordSupportSource F contextBits entry arity (source, witness.run source)) :
    Program Context F.K contextBits E :=
  (recordWitnessEvaluatorProgram F contextBits fallback operation entry arity
    malTsev structureData defaultContext height).comp
      (((Program.identity contextBits).fanout witness).certifyOutput sound)

/-- Given a support witness that is sound at every source, the record evaluator returns the sum of
    the entry weight over all assignments of the source's arity. -/
theorem recordEntryWitnessEvaluatorProgram_exact
    (witness : Program Context (List Unit × List (List (Fin d))) contextBits FullFrame)
    (sound : ∀ source, IsRecordSupportSource F contextBits entry arity (source, witness.run source))
    (source : Context) :
    (recordEntryWitnessEvaluatorProgram F contextBits fallback operation entry arity
      malTsev structureData defaultContext height witness sound).run source =
      ∑ assignment : Fin (arity source) → Fin d, entry.run (source, List.ofFn assignment) := by
  have exact := recordWitnessEvaluatorProgram_exact F contextBits fallback operation entry arity
    malTsev structureData defaultContext height ⟨(source, witness.run source), sound source⟩
  rw [(sound source).arity] at exact
  exact exact

end SymPlGH.Problem.CaiChen
