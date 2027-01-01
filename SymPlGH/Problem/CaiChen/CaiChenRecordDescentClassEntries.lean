module

public import SymPlGH.Problem.CaiChen.CaiChenRecordDescentRayTable
public import SymPlGH.Problem.CaiChen.CaiChenEntryRayClassEntries

/-!
# Building the next marginal's class witnesses

The active split's certified ray table and frame feed the class
splitter. One support witness and the preceding history suffice
to print the next family of exact selectors.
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

local notation "P" => F.toMatrixValuePresentation d
local notation "Host" => CertifiedRecordHistory F contextBits fallback operation entry
local notation "HostBits" => certifiedRecordHistoryBits F contextBits fallback operation entry
local notation "Writer" => certifiedRecordHistoryRowProgram F contextBits fallback operation entry
local notation "Ambient" => physicalTypeSearchSourceEncoding d
local notation "StageBits" => recordDescentStateBits F contextBits fallback operation entry arity
local notation "Entries" => listBitEncoding (splitLocalClassEntryEncoding P)
local notation "ready" => fun source : Host => recordHistoryPrefixArity F (Subtype.val source)
local notation "current" => fun source : Host => recordHistoryMarginal F contextBits entry (Subtype.val source)
local notation "Complete" => EntryRayCertifiedTable P (ready) (current)

/-- Helper `recordDescendEmptyTable` of this file. -/
def recordDescendEmptyTable : EntryRayCertifiedTable P (ready) (current) := by
  let idle : Host := ⟨((defaultContext, []), []), by
    exact ⟨by simp, fun _ prior => False.elim (Nat.not_lt_zero _ prior)⟩⟩
  refine ⟨(idle, []), ⟨[], rfl, by simp, ?_⟩⟩
  intro pre live
  exfalso
  apply live
  funext c
  simp [idle, recordHistoryMarginal, nonplanarRowVector]
  rfl

/-- Helper `recordDescendCacheReset` of this file. -/
abbrev recordDescendCacheReset : PhysicalTypeSearchFullState (EntryRayCertifiedTable P
    (ready) (current)) d :=
  ((recordDescendEmptyTable F contextBits fallback operation entry defaultContext, ([], [])), (([], []), []))

/-- Helper `recordDescendMovedReset` of this file. -/
abbrev recordDescendMovedReset :
    PhysicalTypeSearchFullState (NumericSwapSequenceContext (EntryRayCertifiedTable P (ready) (current))) d :=
  (((recordDescendEmptyTable F contextBits fallback operation entry defaultContext, []), ([], [])), (([], []), []))

local notation "initCache" => recordDescendCacheReset F contextBits fallback operation entry defaultContext
local notation "initMoved" => recordDescendMovedReset F contextBits fallback operation entry defaultContext

/-- Read the current markers and the costed class family of one
descent iteration. -/
def recordDescendClassEntriesProgram :
    Program (RecordDescentState F contextBits fallback operation entry arity)
      (List (SplitLocalClassEntry P)) StageBits Entries := by
  let ambient := (projectSecond (recordHistoryContextBits contextBits F d) Ambient).restrictInput
    (predicate := IsRecordDescentState F contextBits fallback operation entry arity)
  let table := recordDescendTableProgram F contextBits fallback operation entry arity malTsev structureData
  exact (entryRayClassEntriesProgram P HostBits fallback operation Writer (ready) (current)
    (certifiedRecordHistoryRowProgram_exact F contextBits fallback operation entry) initCache initMoved).comp
      (table.fanout ambient)

/-- Descending gives exactly `d` class entries, and each entry's list has length at most `n * d + n
    * d * d`, where `n` is the length of the state's row list. -/
theorem recordDescendClassEntriesProgram_shape
    (state : RecordDescentState F contextBits fallback operation entry arity) :
    let entries := (recordDescendClassEntriesProgram F contextBits fallback operation entry arity
      malTsev structureData defaultContext).run state
    entries.length = d ∧
      ∀ item ∈ entries, item.2.2.2.length ≤ state.val.2.1.length * d + state.val.2.1.length * d * d :=
  entryRayClassEntriesProgram_shape P HostBits fallback operation Writer (ready) (current)
    (certifiedRecordHistoryRowProgram_exact F contextBits fallback operation entry) initCache initMoved
    ((recordDescendTableProgram F contextBits fallback operation entry arity malTsev structureData).run state)
    state.val.2.1 state.val.2.2

/-- At a positive-sized prefix the physical class entries give all
the local selector equations and a frame of each occupied class. -/
theorem recordDescendClassEntriesProgram_correct
    (state : RecordDescentState F contextBits fallback operation entry arity)
    (active : 0 < state.val.2.1.length) :
    let f := recordHistoryMarginal F contextBits entry state.val.1
    let table := (recordDescendTableProgram F contextBits fallback operation entry arity malTsev structureData).run state
    let entries := (recordDescendClassEntriesProgram F contextBits fallback operation entry arity
      malTsev structureData defaultContext).run state
    ∃ packet : LocalHigherRowPacket P f,
      IsPhysicalHigherClassEntryFamily P f packet operation entries ∧
        ∀ item ∈ entries, item.2.1 = table.val.2.getD item.1.val (List.replicate d 0) := by
  let table := (recordDescendTableProgram F contextBits fallback operation entry arity malTsev structureData).run state
  have positive : 0 < recordHistoryPrefixArity F state.val.1 := state.property.markerCount ▸ active
  have sourceValid := recordDescendRayInput_valid F contextBits fallback operation entry arity structureData state
  let packet := entryRayLocalHigherPacket P HostBits fallback Writer (ready) (current) table
    (certifiedRecordHistoryRowProgram_exact F contextBits fallback operation entry table.val.1)
  have valid := entryRayClassEntriesProgram_correct P HostBits fallback operation Writer (ready) (current)
    (certifiedRecordHistoryRowProgram_exact F contextBits fallback operation entry)
    initCache initMoved table malTsev positive
    sourceValid.1.preserves sourceValid.2.2 state.val.2.1 state.property.markerCount state.val.2.2
    state.property.rowLengths state.property.frame
  refine ⟨packet, valid, ?_⟩
  intro item member
  exact ((valid.1 item member).1).trans
    (physicalRayVector_ofFn_certifiedEntryTable P (ready) (current) table item.1)

end SymPlGH.Problem.CaiChen
