module

public import SymPlGH.Problem.CaiChen.CaiChenCertifiedRecordHistory
public import SymPlGH.Problem.CaiChen.CaiChenEntryMarginalDescendWitness

/-!
# The state of an exact record descent

The source retains its original arity and entry reader. The state
stores the class history and a frame of the current row support.
Its proof fields leave the encoded state word unchanged.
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

/-- The raw state of a record descent. -/
abbrev RawRecordDescentState (Context : Type) (F : ExactFieldPresentation) (d : ℕ) :=
  EntryRaySource (RecordHistoryContext Context F d) d

local notation "Raw" => RawRecordDescentState Context F d
local notation "RawHostBits" => recordHistoryContextBits contextBits F d
local notation "RawBits" => entryRaySourceBits RawHostBits d
local notation "Ambient" => physicalTypeSearchSourceEncoding d

/-- The proof of the retained state invariants. -/
structure IsRecordDescentState (state : RawRecordDescentState Context F d) : Prop where
  arity : state.1.1.2.length = arity state.1.1.1
  history : IsExactRecordClassHistory F contextBits fallback operation entry state.1
  markerCount : state.2.1.length = recordHistoryPrefixArity F state.1
  rowLengths : ∀ row ∈ state.2.2, row.length = recordHistoryPrefixArity F state.1
  frame : MalTsevFrame
    (fun pre => nonplanarRowVector (recordHistoryMarginal F contextBits entry state.1) pre ≠ 0)
    (fun pre => List.ofFn pre ∈ state.2.2)

/-- Valid record descent states. -/
abbrev RecordDescentState :=
  {state : RawRecordDescentState Context F d //
    IsRecordDescentState F contextBits fallback operation entry arity state}

/-- The bit encoding of `RecordDescentState F contextBits fallback operation entry arity`. -/
abbrev recordDescentStateBits :
    BitEncoding (RecordDescentState F contextBits fallback operation entry arity) :=
  BitEncoding.restrict RawBits (IsRecordDescentState F contextBits fallback operation entry arity)

/-- The supplied full-assignment witness frames exactly the support
of the entry program at the encoded source arity. -/
structure IsRecordSupportSource (source : EntryRaySource Context d) : Prop where
  arity : source.2.1.length = arity source.1
  rowLengths : ∀ row ∈ source.2.2, row.length = source.2.1.length
  frame : MalTsevFrame
    (fun tuple : Fin source.2.1.length → Fin d => entry.run (source.1, List.ofFn tuple) ≠ 0)
    (fun tuple => List.ofFn tuple ∈ source.2.2)

/-- Start with no class entries and project the supplied full witness
to the terminal row support. -/
def recordDescentInitialProgram :
    Program (EntryRaySource Context d) (RawRecordDescentState Context F d)
      (entryRaySourceBits contextBits d) RawBits := by
  let markerBits := listBitEncoding unitBitEncoding
  let rowsBits := listBitEncoding (listBitEncoding (finBitEncoding d))
  let input := entryRaySourceBits contextBits d
  let original := projectFirst contextBits Ambient
  let frame := projectSecond contextBits Ambient
  let markers := (projectFirst markerBits rowsBits).comp frame
  let base := original.fanout markers
  let host := base.fanout (constant input (recordClassHistoryBits F d) [])
  let empty := lessThan.comp (((lengthFramedList unitBitEncoding).comp markers).fanout
    (constant input natBitEncoding 1))
  let projected := (entryMarginalRowFrameProgram d).comp frame
  let terminal := (selectByBool Ambient).comp (empty.fanout
    ((constant input Ambient ([], [])).fanout projected))
  exact host.fanout terminal

/-- The initial descent program computes the initial state. -/
theorem recordDescentInitialProgram_run (source : EntryRaySource Context d) :
    (recordDescentInitialProgram F contextBits).run source =
      (((source.1, source.2.1), []),
        if source.2.1.length = 0 then ([], []) else (entryMarginalRowFrameProgram d).run source.2) := by
  simp only [recordDescentInitialProgram, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, constant_run, lengthFramedList_run, lessThan_run, selectByBool_run,
    decide_eq_true_eq, Nat.lt_one_iff]

/-- The seed is valid, including an arity-zero input whose final
value is read directly from the empty assignment. -/
theorem recordDescentInitialProgram_valid
    (structureData : RecordMarginalStructure F contextBits operation entry arity)
    (source : EntryRaySource Context d)
    (valid : IsRecordSupportSource F contextBits entry arity source) :
    IsRecordDescentState F contextBits fallback operation entry arity
      ((recordDescentInitialProgram F contextBits).run source) := by
  rw [recordDescentInitialProgram_run]
  have history : IsExactRecordClassHistory F contextBits fallback operation entry ((source.1, source.2.1), []) :=
    ⟨by simp, fun _ saved => False.elim (Nat.not_lt_zero _ saved)⟩
  by_cases empty : source.2.1.length = 0
  · rw [ite_eq_left empty]
    refine ⟨valid.arity, history, by simp [recordHistoryPrefixArity, empty], by simp, ?_⟩
    constructor
    · simp
    · intro pre live
      apply False.elim
      apply live
      funext c
      simp [recordHistoryMarginal, nonplanarRowVector, empty]
    · intro index first second live _ _
      exfalso
      apply live
      funext c
      simp [recordHistoryMarginal, nonplanarRowVector, empty]
  · rw [ite_eq_right empty]
    let n := recordHistoryPrefixArity (d := d) F ((source.1, source.2.1), [])
    have count : source.2.1.length = n + 1 := by
      have positive : 0 < source.2.1.length := by omega
      exact (recordHistoryPrefixArity_count F contextBits fallback operation entry
        ((source.1, source.2.1), []) history positive).symm
    have exactFrame : MalTsevFrame
        (fun tuple : Fin (n + 1) → Fin d => entry.run (source.1, List.ofFn tuple) ≠ 0)
        (fun tuple => List.ofFn tuple ∈ source.2.2) := by
      have cast := valid.frame.castArity count
      simp only [List.ofFn_congr count] at cast
      exact cast
    have preserves := structureData.supportPreserved source.1 (n + 1) 0 (by
      rw [Nat.add_zero, ← count, valid.arity])
    obtain ⟨hcount, rows, _, hframe⟩ := entryMarginalRowFrameProgram_valid
      (F.toMatrixValuePresentation d) (fun a => entry.run (source.1, a)) 0 fallback operation
      source.2.1 source.2.2 count (fun row mem => (valid.rowLengths row mem).trans count)
      preserves exactFrame
    refine ⟨valid.arity, history, hcount, rows, ?_⟩
    have read : recordHistoryMarginal F contextBits entry ((source.1, source.2.1), []) =
        entryMarginalFunction (t := n + 1) (fun a => entry.run (source.1, a)) 0 := by
      funext tuple
      change (if source.2.1.length = 0 then 0 else
        entryMarginalFunction (fun a => entry.run (source.1, a)) 0 tuple) = _
      rw [ite_eq_right empty]
    change MalTsevFrame
      (fun pre => nonplanarRowVector (recordHistoryMarginal F contextBits entry ((source.1, source.2.1), [])) pre ≠ 0)
      (fun pre => List.ofFn pre ∈ ((entryMarginalRowFrameProgram d).run source.2).2)
    rw [read]
    exact hframe

end SymPlGH.Problem.CaiChen
