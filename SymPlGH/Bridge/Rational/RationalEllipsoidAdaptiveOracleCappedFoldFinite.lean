module

public import SymPlGH.Complexity.Structured.RationalEllipsoidAdaptiveOracleCappedFoldProgram
public import SymPlGH.Bridge.Rational.RationalEllipsoidAdaptiveOracleStepFinite
public import SymPlGH.Bridge.Rational.RationalEllipsoidGuardedFoldInvariant

/-!
# Typed finite readout of capped adaptive oracle iteration

The typed recurrence queries the same normalized half-gap source at
each new center. Acceptance and inconsistent-zero outcomes absorb
later clock ticks. A cut advances the typed guarded ellipsoid state.
Its canonical printed lists agree with the costed physical fold when
every state fits the supplied payload cap.
-/

@[expose] public section

namespace SymPlGH.Bridge

set_option maxRecDepth 8192

open SymPlGH.Core
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev CappedAdaptiveSource {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    (List (List ℚ) × List ℚ) ×
      (List (List ℚ) × List Unit) :=
  ((List.ofFn fun row : Fin m => List.ofFn (A row),
      List.ofFn b),
    ([], List.replicate n ()))

/-- Typed status, rational ellipsoid, and completed-cut markers. -/
abbrev RationalEllipsoidAdaptiveTypedState (n : ℕ) :=
  Option (Option Unit) ×
    (RationalEllipsoidTypedState n × List Unit)

/-- Canonical physical representation of a typed adaptive state. -/
def rationalEllipsoidAdaptiveTypedState_print
    {n : ℕ} (state : RationalEllipsoidAdaptiveTypedState n) :
    Option (Option Unit) ×
      ((List ℚ × List (List ℚ)) × List Unit) :=
  (state.1,
    ((List.ofFn state.2.1.1,
        List.ofFn fun row : Fin n =>
          List.ofFn (state.2.1.2 row)),
      state.2.2))

/-- One typed adaptive step. The central normal is read from the
oracle's canonical length-`n` output. -/
noncomputable def rationalEllipsoidAdaptiveTypedTick
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (state : RationalEllipsoidAdaptiveTypedState n) :
    RationalEllipsoidAdaptiveTypedState n :=
  if state.1 = some (some ()) then
    match rationalNormalizedFullInequalityInfinityCentralOracleProgram.run
      (CappedAdaptiveSource A b, List.ofFn state.2.1.1) with
    | none => (none, state.2)
    | some none => (some none, state.2)
    | some (some cut) =>
        (some (some ()),
          (rationalEllipsoidGuardedTypedStep state.2.1
            (fun index => cut.1[index.val]!) state.2.2,
            state.2.2 ++ [()]))
  else state

/-- One physical clock tick agrees with the canonical printing of
the typed adaptive step. -/
theorem rationalEllipsoidAdaptiveTypedTick_physical
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (state : RationalEllipsoidAdaptiveTypedState n) :
    rationalEllipsoidAdaptiveOracleTickProgram.run
      ((CappedAdaptiveSource A b,
        rationalEllipsoidAdaptiveTypedState_print state), ()) =
      (CappedAdaptiveSource A b,
        rationalEllipsoidAdaptiveTypedState_print
          (rationalEllipsoidAdaptiveTypedTick A b state)) := by
  rcases state with ⟨status, ⟨ellipsoid, completed⟩⟩
  cases status with
  | none =>
      simp [rationalEllipsoidAdaptiveOracleTickProgram_run,
        rationalEllipsoidAdaptiveTypedTick,
        rationalEllipsoidAdaptiveTypedState_print]
  | some inner =>
      cases inner with
      | none =>
          simp [rationalEllipsoidAdaptiveOracleTickProgram_run,
            rationalEllipsoidAdaptiveTypedTick,
            rationalEllipsoidAdaptiveTypedState_print]
      | some tag =>
          cases tag
          simp only [rationalEllipsoidAdaptiveOracleTickProgram_run,
            rationalEllipsoidAdaptiveTypedTick,
            rationalEllipsoidAdaptiveTypedState_print,
            ↓reduceIte, rationalEllipsoidAdaptiveOracleStepProgram_run]
          cases h :
              rationalNormalizedFullInequalityInfinityCentralOracleProgram.run
                (CappedAdaptiveSource A b,
                  List.ofFn ellipsoid.1) with
          | none => simp
          | some inner =>
              cases inner with
              | none => simp
              | some cut =>
                  obtain ⟨coefficients, hnormal, _, _, _⟩ :=
                    rationalNormalizedFullInequalityInfinityCentralOracleProgram_cut_shape
                      A b ellipsoid.1 cut h
                  have hread :
                      cut.1 =
                        List.ofFn (fun index : Fin n =>
                          cut.1[index.val]!) := by
                    rw [hnormal]
                    simp
                  have hphysical :=
                    rationalEllipsoidGuardedTypedStep_physical_output
                      ellipsoid
                      (fun index : Fin n => cut.1[index.val]!)
                      completed
                  rw [← hread] at hphysical
                  simp only [Option.map_some]
                  rw [hphysical]

/-- Repeated typed steps stop updating after either terminal outcome. -/
noncomputable def rationalEllipsoidAdaptiveTypedIterate
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) :
    List Unit → RationalEllipsoidAdaptiveTypedState n →
      RationalEllipsoidAdaptiveTypedState n
  | [], state => state
  | _ :: rest, state =>
      rationalEllipsoidAdaptiveTypedIterate A b rest
        (rationalEllipsoidAdaptiveTypedTick A b state)

/-- An accepted or infeasible typed status keeps the same state for
any number of remaining clock ticks. -/
theorem rationalEllipsoidAdaptiveTypedIterate_terminal
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (clock : List Unit)
    (status : Option (Option Unit))
    (ellipsoid : RationalEllipsoidTypedState n)
    (completed : List Unit)
    (hterminal : status ≠ some (some ())) :
    rationalEllipsoidAdaptiveTypedIterate A b clock
      (status, (ellipsoid, completed)) =
        (status, (ellipsoid, completed)) := by
  induction clock with
  | nil => rfl
  | cons _ rest ih =>
      simp only [rationalEllipsoidAdaptiveTypedIterate]
      rw [show rationalEllipsoidAdaptiveTypedTick A b
          (status, (ellipsoid, completed)) =
            (status, (ellipsoid, completed)) by
        simp [rationalEllipsoidAdaptiveTypedTick, hterminal]]
      exact ih

/-- The uncapped clock fold is precisely the canonical printing of
the typed recurrence at every finite iteration cap. -/
theorem rationalEllipsoidAdaptiveOracleIterate_typed
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (clock : List Unit)
    (state : RationalEllipsoidAdaptiveTypedState n) :
    rationalEllipsoidAdaptiveOracleIterate clock
      (CappedAdaptiveSource A b,
        rationalEllipsoidAdaptiveTypedState_print state) =
      (CappedAdaptiveSource A b,
        rationalEllipsoidAdaptiveTypedState_print
          (rationalEllipsoidAdaptiveTypedIterate
            A b clock state)) := by
  induction clock generalizing state with
  | nil => rfl
  | cons tick rest ih =>
      cases tick
      change
        rationalEllipsoidAdaptiveOracleIterate rest
          (if (rationalEllipsoidAdaptiveTypedState_print state).1 =
              some (some ()) then
            (CappedAdaptiveSource A b,
              rationalEllipsoidAdaptiveOracleStepProgram.run
                (CappedAdaptiveSource A b,
                  (rationalEllipsoidAdaptiveTypedState_print state).2))
           else
            (CappedAdaptiveSource A b,
              rationalEllipsoidAdaptiveTypedState_print state)) =
        (CappedAdaptiveSource A b,
          rationalEllipsoidAdaptiveTypedState_print
            (rationalEllipsoidAdaptiveTypedIterate A b rest
              (rationalEllipsoidAdaptiveTypedTick A b state)))
      have htick :=
        rationalEllipsoidAdaptiveTypedTick_physical A b state
      rw [rationalEllipsoidAdaptiveOracleTickProgram_run] at htick
      rw [htick]
      exact ih _

/-- On canonical finite inputs, a sufficient payload cap makes the
costed fold equal the repeated typed oracle-and-guarded-step run. -/
theorem rationalEllipsoidAdaptiveOracleCappedFold_typed_of_prefixBound
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (clock : List Unit)
    (state : RationalEllipsoidAdaptiveTypedState n)
    (cap : ℕ)
    (hprefix : ∀ consumed remaining,
      clock = consumed ++ remaining →
      rationalEllipsoidAdaptiveOracleIterationStateEncoding.size
        (rationalEllipsoidAdaptiveOracleIterate consumed
          (CappedAdaptiveSource A b,
            rationalEllipsoidAdaptiveTypedState_print state)) ≤
          cap) :
    rationalEllipsoidAdaptiveOracleCappedFold.run
        ((cap,
          (CappedAdaptiveSource A b,
            rationalEllipsoidAdaptiveTypedState_print state)),
          clock) =
      (cap,
        (CappedAdaptiveSource A b,
          rationalEllipsoidAdaptiveTypedState_print
            (rationalEllipsoidAdaptiveTypedIterate
              A b clock state))) := by
  rw [rationalEllipsoidAdaptiveOracleCappedFold_exact_of_prefixBound
    _ clock cap hprefix]
  rw [rationalEllipsoidAdaptiveOracleIterate_typed]

end SymPlGH.Bridge
