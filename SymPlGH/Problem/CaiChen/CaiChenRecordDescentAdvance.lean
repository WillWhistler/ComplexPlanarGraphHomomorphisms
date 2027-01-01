module

public import SymPlGH.Problem.CaiChen.CaiChenRecordDescentClassEntries

/-!
# One checked descent iteration

A positive prefix produces one class family. All previously
computed suffix families keep their indices, and exact sums over
the live classes produce the next support witness.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Problem.CaiChen

open SymPlGH.Core SymPlGH.Statement SymPlGH.Complexity.Structured PlanarCounting.Statement

private theorem entryMarginalDescendWitnessProgram_succ
    {d t : ℕ} (field : SymPlGH.Statement.Presentation d)
    (entry : List (Fin d) → field.K) (suffix : ℕ) (positive : 0 < t)
    (packet : LocalHigherRowPacket field (entryMarginalFunction (t := t + 1) entry suffix))
    (fallback : Fin d) (operation : Fin d → Fin d → Fin d → Fin d)
    (malTsev : IsMalTsev operation)
    (preserves : PreservesRelation operation
      (fun pre : Fin t → Fin d => entryMarginalFunction entry (suffix + 1) pre ≠ 0))
    (markers : List Unit) (markerCount : markers.length = t)
    (entries : List (SplitLocalClassEntry field))
    (valid : IsPhysicalHigherClassEntryFamily field (entryMarginalFunction (t := t + 1) entry suffix)
      packet operation entries) :
    let output := (entryMarginalDescendWitnessProgram field fallback operation).run (markers, entries)
    output.1.length = t - 1 ∧ (∀ row ∈ output.2, row.length = t - 1) ∧
      MalTsevFrame
        (fun pre : Fin (t - 1) → Fin d =>
          nonplanarRowVector (entryMarginalFunction entry (suffix + 1)) pre ≠ 0)
        (fun pre => List.ofFn pre ∈ output.2) := by
  cases t with
  | zero => omega
  | succ t =>
    have exact := entryMarginalDescendWitnessProgram_correct field entry suffix packet fallback
      operation malTsev preserves markers markerCount entries valid
    exact ⟨exact.1, exact.2.1, exact.2.2.2⟩

variable {Context : Type} {d : ℕ}
variable (F : ExactFieldPresentation) (contextBits : BitEncoding Context)
variable (fallback : Fin d) (operation : Fin d → Fin d → Fin d → Fin d)
variable (entry : Program (RecordEntryQuery Context d) F.K
  (recordEntryQueryBits contextBits) F.toValueCodecPresentation.bitEncoding)
variable (arity : Context → ℕ)
variable (malTsev : IsMalTsev operation)
variable (structureData : RecordMarginalStructure F contextBits operation entry arity)
variable (defaultContext : Context)

local notation "P" => F.toMatrixValuePresentation d
local notation "Markers" => listBitEncoding unitBitEncoding
local notation "History" => recordClassHistoryBits F d
local notation "Base" => prodBitEncoding contextBits Markers
local notation "HostBits" => recordHistoryContextBits contextBits F d
local notation "Ambient" => physicalTypeSearchSourceEncoding d
local notation "RawBits" => entryRaySourceBits HostBits d
local notation "StageBits" => recordDescentStateBits F contextBits fallback operation entry arity
local notation "Entries" => listBitEncoding (splitLocalClassEntryEncoding P)
local notation "currentEntries" => recordDescendClassEntriesProgram F contextBits fallback operation entry arity
  malTsev structureData defaultContext

/-- Print the new history and witness when a split remains. At
prefix length zero, the encoded state stays as it is. -/
def recordDescentAdvanceRawProgram :
    Program (RecordDescentState F contextBits fallback operation entry arity)
      (RawRecordDescentState Context F d) StageBits RawBits := by
  let raw := Program.eraseSubtype RawBits (IsRecordDescentState F contextBits fallback operation entry arity)
  let host := (projectFirst HostBits Ambient).comp raw
  let base := (projectFirst Base History).comp host
  let past := (projectSecond Base History).comp host
  let stored := (appendFramedList Entries).comp
    (past.fanout ((singletonFramedList Entries).comp currentEntries))
  let witness := (projectSecond HostBits Ambient).comp raw
  let markers := (projectFirst Markers (listBitEncoding (listBitEncoding (finBitEncoding d)))).comp witness
  let projected := (entryMarginalDescendWitnessProgram P fallback operation).comp (markers.fanout currentEntries)
  let updated := (base.fanout stored).fanout projected
  let more := lessThan.comp ((constant StageBits natBitEncoding 0).fanout
    ((lengthFramedList unitBitEncoding).comp markers))
  exact (selectByBool RawBits).comp (more.fanout (updated.fanout raw))

/-- The raw descent advance program computes one advance. -/
theorem recordDescentAdvanceRawProgram_run
    (state : RecordDescentState F contextBits fallback operation entry arity) :
    (recordDescentAdvanceRawProgram F contextBits fallback operation entry arity
      malTsev structureData defaultContext).run state =
      if 0 < state.val.2.1.length then
        let classes := (currentEntries).run state
        ((state.val.1.1, state.val.1.2 ++ [classes]),
          (entryMarginalDescendWitnessProgram P fallback operation).run (state.val.2.1, classes))
      else state.val := by
  simp only [recordDescentAdvanceRawProgram, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, Program.eraseSubtype_run, appendFramedList_run, singletonFramedList_run,
    constant_run, lengthFramedList_run, lessThan_run, selectByBool_run, decide_eq_true_eq]

/-- Advancing a descent state gives a descent state. -/
theorem recordDescentAdvanceRawProgram_valid
    (state : RecordDescentState F contextBits fallback operation entry arity) :
    IsRecordDescentState F contextBits fallback operation entry arity
      ((recordDescentAdvanceRawProgram F contextBits fallback operation entry arity
        malTsev structureData defaultContext).run state) := by
  rw [recordDescentAdvanceRawProgram_run]
  by_cases active : 0 < state.val.2.1.length
  · rw [ite_eq_left active]
    let source := state.val.1
    let t := recordHistoryPrefixArity F source
    let suffix := source.2.length
    let entries := (currentEntries).run state
    let original : List (Fin d) → F.K := fun a => entry.run (source.1.1, a)
    have positive : 0 < t := by
      change 0 < recordHistoryPrefixArity F state.val.1
      exact state.property.markerCount ▸ active
    have npos : 0 < source.1.2.length := by
      change 0 < source.1.2.length - (source.2.length + 1) at positive
      omega
    have count : t + 1 + suffix = source.1.2.length :=
      recordHistoryPrefixArity_count F contextBits fallback operation entry source state.property.history npos
    have fEq : recordHistoryMarginal F contextBits entry source =
        entryMarginalFunction (t := t + 1) original suffix := by
      funext tuple
      rw [recordHistoryMarginal, ite_eq_right (by omega)]
    have classData := recordDescendClassEntriesProgram_correct F contextBits fallback operation entry arity
      malTsev structureData defaultContext state active
    let goodClassFamily (f : (Fin (t + 1) → Fin d) → (P).K) :=
      ∃ packet : LocalHigherRowPacket P f,
        IsPhysicalHigherClassEntryFamily P f packet operation entries
    have originalData : goodClassFamily (recordHistoryMarginal F contextBits entry source) := by
      obtain ⟨packet, valid, _⟩ := classData
      exact ⟨packet, valid⟩
    obtain ⟨packet, valid⟩ := (congrArg goodClassFamily fEq).mp originalData
    have read (pre : List (Fin d)) (align : pre.length + suffix + 1 = source.1.2.length) :
        (higherClassNormalizedPacketSelectorProgram P fallback operation).run (pre, entries) =
          (normalizedFieldRowPacketProgram P fallback).run
            (List.ofFn (fun c : Fin d => suffixMarginal original suffix (pre ++ [c]))) := by
      have length : pre.length = t := by omega
      let tuple : Fin t → Fin d := Encoding.Table.entry pre length
      have printed : List.ofFn tuple = pre := Encoding.Table.ofFn_entry _ _
      have selected := higherClassNormalizedPacketSelector_eq_normalizedRow P
        (entryMarginalFunction original suffix) packet fallback operation malTsev entries valid tuple
      rw [printed] at selected
      have values : nonplanarRowVector (entryMarginalFunction original suffix) tuple =
          (fun c : Fin d => (suffixMarginal original suffix (pre ++ [c]) : (P).K)) := by
        funext c
        change entryMarginalFunction original suffix (Fin.snoc tuple c) = _
        rw [entryMarginalFunction_snoc, printed]
        rfl
      exact selected.trans (congrArg (Program.run (normalizedFieldRowPacketProgram P fallback))
        (congrArg List.ofFn values))
    let next : RecordHistoryContext Context F d := (source.1, source.2 ++ [entries])
    have nextHistory := IsExactRecordClassHistory.append F contextBits fallback operation entry source
      state.property.history entries (by omega) read
    have nextArity : recordHistoryPrefixArity F next = t - 1 := by
      simp only [recordHistoryPrefixArity, next, List.length_append, List.length_singleton]
      omega
    have nextSupport := structureData.supportPreserved source.1.1 t (suffix + 1) (by
      have originalArity := state.property.arity
      change source.1.2.length = arity source.1.1 at originalArity
      omega)
    have projected := entryMarginalDescendWitnessProgram_succ P original suffix positive packet fallback
      operation malTsev nextSupport state.val.2.1 state.property.markerCount entries valid
    refine ⟨state.property.arity, nextHistory, ?_, ?_, ?_⟩
    · change _ = recordHistoryPrefixArity F next
      rw [nextArity]
      exact projected.1
    · intro row member
      change row.length = recordHistoryPrefixArity F next
      rw [nextArity]
      exact projected.2.1 row member
    · change MalTsevFrame (fun pre => nonplanarRowVector (recordHistoryMarginal F contextBits entry next) pre ≠ 0) _
      have fNext : recordHistoryMarginal F contextBits entry next =
          entryMarginalFunction original (suffix + 1) := by
        funext tuple
        rw [recordHistoryMarginal, ite_eq_right (show next.1.2.length ≠ 0 from by
          change source.1.2.length ≠ 0
          omega)]
        simp only [next, List.length_append, List.length_singleton]
        rfl
      rw [fNext, nextArity]
      exact projected.2.2
  · rw [ite_eq_right active]
    exact state.property

/-- The costed transition on certified physical states. -/
def recordDescentAdvanceProgram :
    Program (RecordDescentState F contextBits fallback operation entry arity)
      (RecordDescentState F contextBits fallback operation entry arity) StageBits StageBits :=
  (recordDescentAdvanceRawProgram F contextBits fallback operation entry arity
    malTsev structureData defaultContext).certifyOutput
    (recordDescentAdvanceRawProgram_valid F contextBits fallback operation entry arity
      malTsev structureData defaultContext)

end SymPlGH.Problem.CaiChen
