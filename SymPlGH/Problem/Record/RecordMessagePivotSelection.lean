module

public import SymPlGH.Problem.Record.RecordMessagePivotStep
public import SymPlGH.Core.ExactPivotSampleInsert

/-!
# Costed spanning witnesses for a fixed-width message list

Every pass visits the whole framed list. The schedule is the fixed list of
coordinates, so standard composition supplies a polynomial-time machine for
arbitrary roster lengths at each fixed field and width.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured
open SymPlGH.Statement

variable {d : ℕ} (P : Presentation d) {W : Type} (witnessBits : BitEncoding W) {width : ℕ}

private def initialPivotState (source : List (WitnessMessage P.K W width)) :
    MessagePivotState P.K W width :=
  ([], source.map fun row => (row, row.2))

abbrev messageRowBits (width : ℕ) := prodBitEncoding witnessBits (homogeneousFinitePiEncoding P.bitEncoding width)

def initialPivotStateProgram (width : ℕ) :
    Program (List (WitnessMessage P.K W width)) (MessagePivotState P.K W width)
      (listBitEncoding (messageRowBits P witnessBits width))
      (messagePivotStateBits P witnessBits width) := by
  let row := messageRowBits P witnessBits width
  let rows := listBitEncoding row
  let initialise := (Program.identity row).fanout (projectSecond witnessBits (homogeneousFinitePiEncoding P.bitEncoding width))
  exact (constant rows rows []).fanout (mapFramedList initialise)

def messagePivotPassesProgram (coordinates : List (Fin width)) :
    Program (MessagePivotState P.K W width) (MessagePivotState P.K W width)
      (messagePivotStateBits P witnessBits width) (messagePivotStateBits P witnessBits width) :=
  match coordinates with
  | [] => Program.identity (messagePivotStateBits P witnessBits width)
  | coordinate :: tail =>
      (messagePivotPassesProgram tail).comp (messagePivotStepProgram P witnessBits coordinate)

private theorem messagePivotPassesProgram_run (coordinates : List (Fin width))
    (state : MessagePivotState P.K W width) :
    (messagePivotPassesProgram P witnessBits coordinates).run state =
      coordinates.foldl (fun state i => (messagePivotStepProgram P witnessBits i).run state) state := by
  induction coordinates generalizing state with
  | nil => rfl
  | cons coordinate tail ih =>
      exact ih ((messagePivotStepProgram P witnessBits coordinate).run state)

/-- Keep a spanning roster with at most one original witness per coordinate. -/
def messagePivotSelectionProgram (width : ℕ) :
    Program (List (WitnessMessage P.K W width)) (List (WitnessMessage P.K W width))
      (listBitEncoding (messageRowBits P witnessBits width))
      (listBitEncoding (messageRowBits P witnessBits width)) := by
  let row := messageRowBits P witnessBits width
  let residual := prodBitEncoding row (homogeneousFinitePiEncoding P.bitEncoding width)
  exact (projectFirst (listBitEncoding row) (listBitEncoding residual)).comp
    ((messagePivotPassesProgram P witnessBits (List.finRange width)).comp
      (initialPivotStateProgram P witnessBits width))

private theorem messagePivotSelectionProgram_run (source : List (WitnessMessage P.K W width)) :
    (messagePivotSelectionProgram P witnessBits width).run source =
      ((List.finRange width).foldl
        (fun state i => (messagePivotStepProgram P witnessBits i).run state)
        (initialPivotState P source)).1 := by
  rw [messagePivotSelectionProgram, Program.comp_run, Program.comp_run, projectFirst_run,
    messagePivotPassesProgram_run]
  rfl

private def PivotSpanInvariant (source : List (WitnessMessage P.K W width))
    (state : MessagePivotState P.K W width) : Prop :=
  state.2.map Prod.fst = source ∧
    (∀ row ∈ state.1, row ∈ source) ∧
    ∀ row ∈ state.2, row.1.2 - row.2 ∈ sampleVectorSpan Prod.snd state.1

private theorem initialPivotState_invariant (source : List (WitnessMessage P.K W width)) :
    PivotSpanInvariant P source (initialPivotState P source) := by
  refine ⟨by simp [initialPivotState, List.map_map, Function.comp_def], by simp [initialPivotState], ?_⟩
  intro row member
  obtain ⟨original, _, rfl⟩ := List.mem_map.mp member
  simp

private theorem pivotStep_preservesSpanInvariant (coordinate : Fin width)
    (source : List (WitnessMessage P.K W width)) (state : MessagePivotState P.K W width)
    (invariant : PivotSpanInvariant P source state) :
    PivotSpanInvariant P source ((messagePivotStepProgram P witnessBits coordinate).run state) := by
  classical
  let pivot := messagePivotAt P coordinate state.2
  let vector := (pivot.map Prod.snd).getD 0
  let kept := state.1 ++ (pivot.map Prod.fst).toList
  let rest := state.2.map fun row => (row.1, cancelMessageAt coordinate row.2 vector)
  rcases invariant with ⟨originals, retained, difference⟩
  have grows : sampleVectorSpan Prod.snd state.1 ≤ sampleVectorSpan Prod.snd kept :=
    sampleVectorSpan_mono _ _ _ (fun _ h => List.mem_append_left _ h)
  have vectorMem : vector ∈ sampleVectorSpan Prod.snd kept := by
    cases chosen : pivot with
    | none => simp [vector, chosen]
    | some row =>
        have member := (messagePivotAt_eq_some P coordinate state.2 chosen).1
        have keptRow : row.1 ∈ kept := by simp [kept, chosen]
        have inSpan : row.1.2 ∈ sampleVectorSpan Prod.snd kept :=
          Submodule.subset_span ⟨row.1, keptRow, rfl⟩
        simpa [vector, chosen] using sub_mem inSpan (grows (difference row member))
  rw [messagePivotStepProgram_run]
  change PivotSpanInvariant P source (kept, rest)
  refine ⟨?_, ?_, ?_⟩
  · simpa [rest, List.map_map, Function.comp_def] using originals
  · intro row member
    rcases List.mem_append.mp member with old | added
    · exact retained row old
    · cases chosen : pivot with
      | none => simp [chosen] at added
      | some pivotRow =>
          have equal : row = pivotRow.1 := by simpa [chosen] using added
          have inOriginals : pivotRow ∈ state.2 :=
            (messagePivotAt_eq_some P coordinate state.2 chosen).1
          rw [equal, ← originals]
          exact List.mem_map.mpr ⟨pivotRow, inOriginals, rfl⟩
  · intro row member
    obtain ⟨old, oldMember, rfl⟩ := List.mem_map.mp member
    have subtract : old.1.2 - cancelMessageAt coordinate old.2 vector =
        (old.1.2 - old.2) + (old.2 coordinate / vector coordinate) • vector := by
      unfold cancelMessageAt
      abel
    rw [subtract]
    exact add_mem (grows (difference old oldMember)) (Submodule.smul_mem _ _ vectorMem)

private theorem pivotStep_zero (coordinate tested : Fin width)
    (state : MessagePivotState P.K W width)
    (already : tested = coordinate ∨ ∀ row ∈ state.2, row.2 tested = 0) :
    ∀ row ∈ ((messagePivotStepProgram P witnessBits coordinate).run state).2, row.2 tested = 0 := by
  rw [messagePivotStepProgram_run]
  intro row member
  obtain ⟨old, oldMember, rfl⟩ := List.mem_map.mp member
  cases chosen : messagePivotAt P coordinate state.2 with
  | none =>
      simp only [Option.map_none, Option.getD_none, cancelMessageAt, Pi.zero_apply,
        div_zero, zero_smul, sub_zero]
      rcases already with rfl | zeros
      · exact messagePivotAt_eq_none P _ _ chosen old oldMember
      · exact zeros old oldMember
  | some pivot =>
      obtain ⟨pivotMember, pivotNonzero⟩ := messagePivotAt_eq_some P coordinate state.2 chosen
      simp only [Option.map_some, Option.getD_some, cancelMessageAt,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rcases already with rfl | zeros
      · rw [div_mul_cancel₀ _ pivotNonzero, sub_self]
      · simp [zeros pivot pivotMember, zeros old oldMember]

private theorem pivotFold_invariant (coordinates : List (Fin width))
    (source : List (WitnessMessage P.K W width)) (state : MessagePivotState P.K W width)
    (invariant : PivotSpanInvariant P source state) :
    PivotSpanInvariant P source
      (coordinates.foldl (fun state i => (messagePivotStepProgram P witnessBits i).run state) state) := by
  induction coordinates generalizing state with
  | nil => exact invariant
  | cons head tail ih => exact ih _ (pivotStep_preservesSpanInvariant P witnessBits head source state invariant)

private theorem pivotFold_zero (coordinates : List (Fin width)) (tested : Fin width)
    (state : MessagePivotState P.K W width)
    (already : tested ∈ coordinates ∨ ∀ row ∈ state.2, row.2 tested = 0) :
    ∀ row ∈ (coordinates.foldl
      (fun state i => (messagePivotStepProgram P witnessBits i).run state) state).2, row.2 tested = 0 := by
  induction coordinates generalizing state with
  | nil => exact already.resolve_left (by simp)
  | cons coordinate tail ih =>
      apply ih
      rcases already with remaining | zeros
      · rcases List.mem_cons.mp remaining with same | rest
        · exact Or.inr (pivotStep_zero P witnessBits coordinate tested state (Or.inl same))
        · exact Or.inl rest
      · exact Or.inr (pivotStep_zero P witnessBits coordinate tested state (Or.inr zeros))

private theorem pivotFold_length (coordinates : List (Fin width))
    (state : MessagePivotState P.K W width) :
    (coordinates.foldl (fun state i => (messagePivotStepProgram P witnessBits i).run state) state).1.length ≤
      state.1.length + coordinates.length := by
  induction coordinates generalizing state with
  | nil => simp
  | cons coordinate tail ih =>
      have tailBound := ih ((messagePivotStepProgram P witnessBits coordinate).run state)
      have stepBound : ((messagePivotStepProgram P witnessBits coordinate).run state).1.length ≤
          state.1.length + 1 := by
        rw [messagePivotStepProgram_run]
        cases messagePivotAt P coordinate state.2 <;> simp
      simp only [List.length_cons, List.foldl_cons] at ⊢
      omega

/-- Every retained row is an unchanged input row, the retained rows span
the original messages and at most `width` rows are retained. -/
theorem messagePivotSelectionProgram_spec (source : List (WitnessMessage P.K W width)) :
    let kept := (messagePivotSelectionProgram P witnessBits width).run source
    (∀ row ∈ kept, row ∈ source) ∧
      sampleVectorSpan Prod.snd kept = sampleVectorSpan Prod.snd source ∧
      kept.length ≤ width := by
  classical
  rw [messagePivotSelectionProgram_run]
  let coordinates := List.finRange width
  let initial := initialPivotState P source
  let state := coordinates.foldl
    (fun state i => (messagePivotStepProgram P witnessBits i).run state) initial
  have invariant := pivotFold_invariant P witnessBits coordinates source initial
    (initialPivotState_invariant P source)
  change PivotSpanInvariant P source state at invariant
  rcases invariant with ⟨originals, retained, difference⟩
  refine ⟨retained, ?_, ?_⟩
  · apply le_antisymm (sampleVectorSpan_mono _ _ _ retained)
    apply Submodule.span_le.mpr
    rintro _ ⟨original, member, rfl⟩
    rw [← originals] at member
    obtain ⟨row, rowMember, rfl⟩ := List.mem_map.mp member
    have zero : row.2 = 0 := by
      funext coordinate
      exact pivotFold_zero P witnessBits coordinates coordinate initial
        (Or.inl (List.mem_finRange coordinate)) row rowMember
    change row.1.2 ∈ sampleVectorSpan Prod.snd state.1
    have originalMem := difference row rowMember
    rwa [zero, sub_zero] at originalMem
  · simpa only [initial, initialPivotState, coordinates, List.length_finRange,
      List.length_nil, Nat.zero_add] using pivotFold_length P witnessBits coordinates initial

end SymPlGH.Record
