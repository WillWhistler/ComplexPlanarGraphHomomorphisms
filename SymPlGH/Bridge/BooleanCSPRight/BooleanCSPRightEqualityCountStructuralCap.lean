module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityCappedCountFold
public import SymPlGH.Problem.BooleanCSPNumericIncidenceSize

/-!
# Structural bounds for every equality-scan prefix

Each active step removes one right row, preserves the declared
variable count and shortens the total ordered scope word by two.
The isolate counter grows by at most one per physical marker.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem.CSP

private theorem sum_map_le_of_sublist
    {α : Type} (weight : α → ℕ)
    {kept source : List α} (hsub : kept.Sublist source) :
    (kept.map weight).sum ≤ (source.map weight).sum := by
  induction hsub with
  | slnil => simp
  | cons item hsub ih =>
      simp only [List.map_cons, List.sum_cons]
      omega
  | cons_cons item hsub ih =>
      simp only [List.map_cons, List.sum_cons]
      omega

/-- The retained-slot numeric deletion cannot add a scope entry,
including when its selected row is malformed or out of range. -/
theorem rightEqualityRawMerge_scopeEntryCount_le
    (selected first second : ℕ) (code : RawInstance) :
    (rightEqualityRawMerge selected first second code).scopeEntryCount ≤
      code.scopeEntryCount := by
  have hsub : (code.constraints.eraseIdx selected).Sublist
      code.constraints := List.eraseIdx_sublist _ _
  have hsum := sum_map_le_of_sublist
    (fun row : RawConstraint => row.scope.length) hsub
  simpa [rightEqualityRawMerge, RawInstance.scopeEntryCount,
    RawConstraint.redirectVariable, List.map_map,
    Function.comp_def] using hsum

/-- One total numeric tick preserves the variable count and never
increases the number of rows or stored ordered scope positions. -/
theorem rightEqualityCountStep_structural
    (equalityLabel : ℕ) (state : RawInstance × ℕ) :
    (rightEqualityCountStep equalityLabel state).1.variableCount =
        state.1.variableCount ∧
      (rightEqualityCountStep equalityLabel state).1.constraints.length ≤
        state.1.constraints.length ∧
      (rightEqualityCountStep equalityLabel state).1.scopeEntryCount ≤
        state.1.scopeEntryCount ∧
      (rightEqualityCountStep equalityLabel state).2 ≤
        state.2 + 1 := by
  by_cases hfound : rightEqualityFirstRawIndex equalityLabel state.1 <
      state.1.constraints.length
  · have hscope := rightEqualityRawMerge_scopeEntryCount_le
      (rightEqualityFirstRawIndex equalityLabel state.1)
      (rightEqualitySelectedEndpoints
        (rightEqualityFirstRawIndex equalityLabel state.1) state.1).1
      (rightEqualitySelectedEndpoints
        (rightEqualityFirstRawIndex equalityLabel state.1) state.1).2
      state.1
    constructor
    · simp [rightEqualityCountStep, rightEqualityFirstRawNumericStep,
        hfound, rightEqualityRawMerge]
    constructor
    · rw [rightEqualityCountStep_active_length equalityLabel
        state hfound]
      omega
    constructor
    · simpa [rightEqualityCountStep,
        rightEqualityFirstRawNumericStep, hfound] using hscope
    · by_cases hpair :
        (rightEqualitySelectedEndpoints
          (rightEqualityFirstRawIndex equalityLabel state.1) state.1).1 =
        (rightEqualitySelectedEndpoints
          (rightEqualityFirstRawIndex equalityLabel state.1) state.1).2
      · simp [rightEqualityCountStep, rightEqualityFirstRawNumericStep,
          hfound, hpair]
      · simp [rightEqualityCountStep, rightEqualityFirstRawNumericStep,
          hfound, hpair]
  · have habsent : state.1.constraints.length ≤
        rightEqualityFirstRawIndex equalityLabel state.1 :=
      Nat.not_lt.mp hfound
    rw [rightEqualityCountStep_absent equalityLabel state habsent]
    exact ⟨rfl, le_rfl, le_rfl, by omega⟩

/-- Any physical marker prefix preserves the variable dimension and
its row/scope sizes remain below the initial numeric source sizes. -/
theorem rightEqualityCountTrace_structural
    (equalityLabel : ℕ) (state : RawInstance × ℕ)
    (markers : List Unit) :
    let final := rightEqualityCountTrace equalityLabel state markers
    final.1.variableCount = state.1.variableCount ∧
      final.1.constraints.length ≤ state.1.constraints.length ∧
      final.1.scopeEntryCount ≤ state.1.scopeEntryCount ∧
      final.2 ≤ state.2 + markers.length := by
  induction markers generalizing state with
  | nil =>
      exact ⟨rfl, le_rfl, le_rfl, by simp⟩
  | cons marker tail ih =>
      let next := rightEqualityCountStep equalityLabel state
      obtain ⟨hvar, hrows, hscope, hcount⟩ :=
        rightEqualityCountStep_structural equalityLabel state
      obtain ⟨hvarTail, hrowsTail, hscopeTail, hcountTail⟩ :=
        ih next
      simp only [rightEqualityCountTrace_cons,
        List.length_cons]
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact hvarTail.trans hvar
      · exact hrowsTail.trans hrows
      · exact hscopeTail.trans hscope
      · change (rightEqualityCountTrace equalityLabel next tail).2 ≤
          state.2 + (marker :: tail).length
        change next.2 ≤ state.2 + 1 at hcount
        simp only [List.length_cons]
        omega

end SymPlGH.Bridge
