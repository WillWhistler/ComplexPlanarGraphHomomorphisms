module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDensePivotStepReplayProgram
public import SymPlGH.Complexity.Structured.FramedListAppend

/-!
# Dense Smith pivot client with inverse column transcript

The client prepends the inverse controls for the current pivot to the
controls for earlier pivots. Its matrix/coset projection is the
ordinary checked pivot client.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev N_finiteNetworkCyclicSmithDensePivotTraceClient := natBitEncoding
abbrev NL_finiteNetworkCyclicSmithDensePivotTraceClient := listBitEncoding N_finiteNetworkCyclicSmithDensePivotTraceClient
abbrev Row_finiteNetworkCyclicSmithDensePivotTraceClient := prodBitEncoding NL_finiteNetworkCyclicSmithDensePivotTraceClient N_finiteNetworkCyclicSmithDensePivotTraceClient
abbrev Rows_finiteNetworkCyclicSmithDensePivotTraceClient := listBitEncoding Row_finiteNetworkCyclicSmithDensePivotTraceClient
noncomputable abbrev FiniteNetworkCyclicSmithDensePivotTraceClient.DenseEncoding :=
  prodBitEncoding unaryNatBitEncoding Rows_finiteNetworkCyclicSmithDensePivotTraceClient
open FiniteNetworkCyclicSmithDensePivotTraceClient
noncomputable abbrev FiniteNetworkCyclicSmithDensePivotTraceClient.PairEncoding :=
  prodBitEncoding DenseEncoding cosetEncoding
noncomputable abbrev FiniteNetworkCyclicSmithDensePivotTraceClient.StateEncoding :=
  prodBitEncoding N_finiteNetworkCyclicSmithDensePivotTraceClient PairEncoding
abbrev FiniteNetworkCyclicSmithDensePivotTraceClient.ControlEncoding :=
  prodBitEncoding (prodBitEncoding N_finiteNetworkCyclicSmithDensePivotTraceClient N_finiteNetworkCyclicSmithDensePivotTraceClient) N_finiteNetworkCyclicSmithDensePivotTraceClient
abbrev FiniteNetworkCyclicSmithDensePivotTraceClient.EntryEncoding :=
  prodBitEncoding boolBitEncoding ControlEncoding
abbrev FiniteNetworkCyclicSmithDensePivotTraceClient.TranscriptEncoding := listBitEncoding EntryEncoding
noncomputable abbrev FiniteNetworkCyclicSmithDensePivotTraceClient.TraceEncoding :=
  prodBitEncoding StateEncoding TranscriptEncoding

private theorem stateAfter_cons'
    {State Entry : Type} (step : State × Entry → State)
    (initial : State) (entry : Entry) (remaining : List Entry) :
    stateAfter step initial (entry :: remaining) =
      stateAfter step (step (initial, entry)) remaining := rfl

/-- The source-paid client keeps the old matrix/coset step and
prepends the newly printed inverse controls. -/
noncomputable def densePivotTraceClientProgram
    (p exponent : ℕ) :
    Program (((ℕ × (DenseSystemWord × CosetWord)) ×
        List DensePivotReplayEntry) × ℕ)
      ((ℕ × (DenseSystemWord × CosetWord)) ×
        List DensePivotReplayEntry)
      (prodBitEncoding TraceEncoding N_finiteNetworkCyclicSmithDensePivotTraceClient) TraceEncoding := by
  let old : Program _
      ((ℕ × (DenseSystemWord × CosetWord)) ×
        List DensePivotReplayEntry)
      (prodBitEncoding TraceEncoding N_finiteNetworkCyclicSmithDensePivotTraceClient) TraceEncoding :=
    projectFirst TraceEncoding N_finiteNetworkCyclicSmithDensePivotTraceClient
  let state : Program _ (ℕ × (DenseSystemWord × CosetWord))
      (prodBitEncoding TraceEncoding N_finiteNetworkCyclicSmithDensePivotTraceClient) StateEncoding :=
    (projectFirst StateEncoding TranscriptEncoding).comp old
  let transcript : Program _ (List DensePivotReplayEntry)
      (prodBitEncoding TraceEncoding N_finiteNetworkCyclicSmithDensePivotTraceClient) TranscriptEncoding :=
    (projectSecond StateEncoding TranscriptEncoding).comp old
  let start : Program _ ℕ
      (prodBitEncoding TraceEncoding N_finiteNetworkCyclicSmithDensePivotTraceClient) N_finiteNetworkCyclicSmithDensePivotTraceClient :=
    (projectFirst N_finiteNetworkCyclicSmithDensePivotTraceClient PairEncoding).comp state
  let pair : Program _ (DenseSystemWord × CosetWord)
      (prodBitEncoding TraceEncoding N_finiteNetworkCyclicSmithDensePivotTraceClient) PairEncoding :=
    (projectSecond N_finiteNetworkCyclicSmithDensePivotTraceClient PairEncoding).comp state
  let system : Program _ DenseSystemWord
      (prodBitEncoding TraceEncoding N_finiteNetworkCyclicSmithDensePivotTraceClient) DenseEncoding :=
    (projectFirst DenseEncoding cosetEncoding).comp pair
  let newEntries : Program _ (List DensePivotReplayEntry)
      (prodBitEncoding TraceEncoding N_finiteNetworkCyclicSmithDensePivotTraceClient) TranscriptEncoding :=
    (densePivotStepReplayProgram p exponent).comp
      (start.fanout system)
  let updated : Program _ (List DensePivotReplayEntry)
      (prodBitEncoding TraceEncoding N_finiteNetworkCyclicSmithDensePivotTraceClient) TranscriptEncoding :=
    (appendFramedList EntryEncoding).comp
      (newEntries.fanout transcript)
  let nextState : Program _ (ℕ × (DenseSystemWord × CosetWord))
      (prodBitEncoding TraceEncoding N_finiteNetworkCyclicSmithDensePivotTraceClient) StateEncoding :=
    (densePivotFoldClientProgram p exponent).comp
      (state.fanout (projectSecond TraceEncoding N_finiteNetworkCyclicSmithDensePivotTraceClient))
  exact nextState.fanout updated

/-- The pivot trace client program computes one traced pivot step. -/
@[simp] theorem densePivotTraceClientProgram_run
    (p exponent start entry : ℕ)
    (system : DenseSystemWord) (coset : CosetWord)
    (transcript : List DensePivotReplayEntry) :
    (densePivotTraceClientProgram p exponent).run
      (((start, (system, coset)), transcript), entry) =
        ((densePivotFoldClientProgram p exponent).run
          ((start, (system, coset)), entry),
          (densePivotStepReplayProgram p exponent).run
            (start, system) ++ transcript) := by
  simp [densePivotTraceClientProgram]

/-- The matrix/coset coordinates of any finite client fold are
exactly those of the pivot fold. -/
theorem densePivotTraceClient_projection
    (p exponent : ℕ)
    (state : ℕ × (DenseSystemWord × CosetWord))
    (transcript : List DensePivotReplayEntry)
    (schedule : List ℕ) :
    (stateAfter (densePivotTraceClientProgram p exponent).run
      (state, transcript) schedule).1 =
        stateAfter (densePivotFoldClientProgram p exponent).run
          state schedule := by
  induction schedule generalizing state transcript with
  | nil => rfl
  | cons entry remaining ih =>
      rw [stateAfter_cons', stateAfter_cons']
      cases state with
      | mk start pair =>
        cases pair with
        | mk system coset =>
          rw [densePivotTraceClientProgram_run]
          exact ih _ _

/-- The transcript controls stay in range across the full
rectangular schedule on canonical input. -/
theorem densePivotTraceClient_entries_valid
    (p exponent : ℕ)
    (state : ℕ × (DenseSystemWord × CosetWord))
    (transcript : List DensePivotReplayEntry)
    (schedule : List ℕ)
    (hwidth : ∀ entry ∈ transcript,
      InverseColumnReplayEntryValid state.2.1.1 entry)
    (hvalid : ∀ consumed remaining,
      schedule = consumed ++ remaining →
      DenseSystemValid (p ^ exponent)
        (stateAfter (densePivotFoldClientProgram p exponent).run
          state consumed).2.1)
    (hshape : ∀ consumed remaining,
      schedule = consumed ++ remaining →
      (stateAfter (densePivotFoldClientProgram p exponent).run
        state consumed).2.1.1 = state.2.1.1) :
    ∀ entry ∈ (stateAfter
      (densePivotTraceClientProgram p exponent).run
        (state, transcript) schedule).2,
      InverseColumnReplayEntryValid state.2.1.1 entry := by
  induction schedule generalizing state transcript with
  | nil => simpa using hwidth
  | cons index remaining ih =>
      let next := (densePivotFoldClientProgram p exponent).run
        (state, index)
      have hnextValid : DenseSystemValid (p ^ exponent)
          next.2.1 := by
        simpa only [next, stateAfter_cons', stateAfter_nil]
          using hvalid [index] remaining (by rfl)
      have hnextShape : next.2.1.1 = state.2.1.1 := by
        simpa only [next, stateAfter_cons', stateAfter_nil]
          using hshape [index] remaining (by rfl)
      have hstepValid := densePivotStepReplayProgram_entries_valid
        p exponent state.1 state.2.1
          (hvalid [] (index :: remaining) (by rfl))
      have hnew : ∀ item ∈
          (densePivotStepReplayProgram p exponent).run
            (state.1, state.2.1) ++ transcript,
          InverseColumnReplayEntryValid next.2.1.1 item := by
        intro item hmem
        rw [hnextShape]
        rcases List.mem_append.mp hmem with hitem | hitem
        · exact hstepValid item hitem
        · exact hwidth item hitem
      have htailValid : ∀ consumed rest,
          remaining = consumed ++ rest →
          DenseSystemValid (p ^ exponent)
            (stateAfter (densePivotFoldClientProgram p exponent).run
              next consumed).2.1 := by
        intro consumed rest hsplit
        have h := hvalid (index :: consumed) rest
          (by simp [hsplit])
        simpa only [stateAfter_cons'] using h
      have htailShape : ∀ consumed rest,
          remaining = consumed ++ rest →
          (stateAfter (densePivotFoldClientProgram p exponent).run
            next consumed).2.1.1 = next.2.1.1 := by
        intro consumed rest hsplit
        have h := hshape (index :: consumed) rest
          (by simp [hsplit])
        simpa only [stateAfter_cons', hnextShape] using h
      change ∀ item ∈
        (stateAfter (densePivotTraceClientProgram p exponent).run
          ((densePivotTraceClientProgram p exponent).run
            ((state, transcript), index)) remaining).2,
          InverseColumnReplayEntryValid state.2.1.1 item
      cases state with
      | mk start pair =>
        cases pair with
        | mk system coset =>
          rw [densePivotTraceClientProgram_run]
          have h := ih next
            ((densePivotStepReplayProgram p exponent).run
              (start, system) ++ transcript)
            hnew htailValid htailShape
          simpa only [next, hnextShape] using h

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
