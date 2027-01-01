module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityCountFoldValue

/-!
# A source-length clock removes every literal right equality

The first-label scanner never adds a right constraint. Every active
tick deletes exactly one row, while an absent label makes all later
ticks idle. Thus one marker per original right row suffices even when
equality rows repeat or occur in arbitrary positions.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem.CSP

/-- An active numeric EQ₂ tick deletes exactly one constraint. This
is independent of any source language or well-formedness premise. -/
theorem rightEqualityCountStep_active_length
    (equalityLabel : ℕ) (state : RawInstance × ℕ)
    (hfound : rightEqualityFirstRawIndex equalityLabel state.1 <
      state.1.constraints.length) :
    (rightEqualityCountStep equalityLabel state).1.constraints.length =
      state.1.constraints.length - 1 := by
  simp [rightEqualityCountStep, rightEqualityFirstRawNumericStep,
    hfound, rightEqualityRawMerge, List.length_eraseIdx_of_lt hfound]

/-- Once the scanned label is absent, an arbitrary suffix of marker
ticks leaves both the numeric code and the correction count fixed. -/
theorem rightEqualityCountTrace_absent
    (equalityLabel : ℕ) (state : RawInstance × ℕ)
    (habsent : state.1.constraints.length ≤
      rightEqualityFirstRawIndex equalityLabel state.1)
    (markers : List Unit) :
    rightEqualityCountTrace equalityLabel state markers = state := by
  induction markers with
  | nil => rfl
  | cons marker tail ih =>
      rw [rightEqualityCountTrace_cons,
        rightEqualityCountStep_absent equalityLabel state habsent]
      exact ih

/-- After as many ticks as the original number of right rows, the
literal equality label is absent. No row-order or distinct-variable
premise is needed. -/
theorem rightEqualityCountTrace_complete
    (equalityLabel : ℕ) (state : RawInstance × ℕ)
    (clock : ℕ) (hclock : state.1.constraints.length ≤ clock) :
    rightEqualityFirstRawIndex equalityLabel
        (rightEqualityCountTrace equalityLabel state
          (List.replicate clock ())).1 =
      (rightEqualityCountTrace equalityLabel state
        (List.replicate clock ())).1.constraints.length := by
  induction clock generalizing state with
  | zero =>
      have hempty : state.1.constraints = [] := by
        cases h : state.1.constraints with
        | nil => rfl
        | cons head tail => simp [h] at hclock
      simp [rightEqualityCountTrace, rightEqualityFirstRawIndex,
        hempty]
  | succ n ih =>
      by_cases hfound : rightEqualityFirstRawIndex equalityLabel
          state.1 < state.1.constraints.length
      · let next := rightEqualityCountStep equalityLabel state
        have hlength : next.1.constraints.length =
            state.1.constraints.length - 1 :=
          rightEqualityCountStep_active_length equalityLabel state hfound
        have hnext : next.1.constraints.length ≤ n := by omega
        simpa only [List.replicate_succ,
          rightEqualityCountTrace_cons, next] using ih next hnext
      · have hnotMem : equalityLabel ∉
            state.1.constraints.map RawConstraint.label := by
          intro hmember
          exact hfound (by
            simpa [rightEqualityFirstRawIndex] using
              (List.idxOf_lt_length_iff.mpr hmember))
        have habsent : state.1.constraints.length ≤
            rightEqualityFirstRawIndex equalityLabel state.1 := by
          exact le_of_eq
            (by simpa [rightEqualityFirstRawIndex] using
              (List.idxOf_of_notMem hnotMem).symm)
        rw [rightEqualityCountTrace_absent equalityLabel state
          habsent (List.replicate (n+1) ())]
        simpa [rightEqualityFirstRawIndex] using
          List.idxOf_of_notMem hnotMem

/-- The physical source's own right-row count is a sufficient clock
for the complete ordinary numeric scan. -/
theorem rightEqualityCountTrace_sourceComplete
    (equalityLabel : ℕ) (code : RawInstance) :
    rightEqualityFirstRawIndex equalityLabel
        (rightEqualityCountTrace equalityLabel (code, 0)
          (List.replicate code.constraints.length ())).1 =
      (rightEqualityCountTrace equalityLabel (code, 0)
        (List.replicate code.constraints.length ())).1.constraints.length :=
  rightEqualityCountTrace_complete equalityLabel (code, 0)
    code.constraints.length le_rfl

end SymPlGH.Bridge
