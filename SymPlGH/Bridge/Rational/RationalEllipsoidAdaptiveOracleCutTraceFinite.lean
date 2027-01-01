module

public import SymPlGH.Bridge.Rational.RationalEllipsoidAdaptiveOracleCappedFoldFinite
public import SymPlGH.Bridge.Rational.RationalEllipsoidGuardedFoldStateSize
public import Mathlib.Tactic

/-!
# Cut trace of a typed adaptive ellipsoid run

An adaptive run performs a guarded step exactly on its cut outcomes.
The list of their typed normals identifies its ellipsoid state with
an ordinary guarded fold and bounds the number of completed cuts by
the physical clock length.
-/

@[expose] public section

namespace SymPlGH.Bridge

set_option maxRecDepth 8192

open SymPlGH.Core
open SymPlGH.Complexity.Structured
open Matrix
open scoped Classical BigOperators

abbrev CutTraceSource {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    (List (List ℚ) × List ℚ) ×
      (List (List ℚ) × List Unit) :=
  ((List.ofFn fun row : Fin m => List.ofFn (A row),
      List.ofFn b),
    ([], List.replicate n ()))

/-- Normals of the central cuts made during a finite adaptive run.
Terminal outcomes contribute no further normals. -/
noncomputable def rationalEllipsoidAdaptiveCutTrace
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) :
    List Unit → RationalEllipsoidAdaptiveTypedState n →
      List (Fin n → ℚ)
  | [], _ => []
  | _ :: rest, state =>
      if state.1 = some (some ()) then
        match rationalNormalizedFullInequalityInfinityCentralOracleProgram.run
          (CutTraceSource A b, List.ofFn state.2.1.1) with
        | some (some cut) =>
            (fun index => cut.1[index.val]!) ::
              rationalEllipsoidAdaptiveCutTrace A b rest
                (rationalEllipsoidAdaptiveTypedTick A b state)
        | _ => []
      else []

/-- The adaptive ellipsoid state equals a guarded fold of exactly its
cut trace, with one completion marker for each cut. -/
theorem rationalEllipsoidAdaptiveTypedIterate_cutTrace
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (clock : List Unit)
    (state : RationalEllipsoidAdaptiveTypedState n) :
    (rationalEllipsoidAdaptiveTypedIterate A b clock state).2 =
      (rationalEllipsoidGuardedTypedFold
          state.2.1 state.2.2
          (rationalEllipsoidAdaptiveCutTrace A b clock state),
        state.2.2 ++
          List.replicate
            (rationalEllipsoidAdaptiveCutTrace A b clock state).length
            ()) := by
  induction clock generalizing state with
  | nil =>
      simp [rationalEllipsoidAdaptiveTypedIterate,
        rationalEllipsoidAdaptiveCutTrace,
        rationalEllipsoidGuardedTypedFold]
  | cons tick rest ih =>
      cases tick
      rcases state with ⟨status, ⟨ellipsoid, completed⟩⟩
      by_cases hactive : status = some (some ())
      · subst status
        cases h :
            rationalNormalizedFullInequalityInfinityCentralOracleProgram.run
              (CutTraceSource A b, List.ofFn ellipsoid.1) with
        | none =>
            simp [rationalEllipsoidAdaptiveTypedIterate,
              rationalEllipsoidAdaptiveTypedTick,
              rationalEllipsoidAdaptiveCutTrace, h,
              rationalEllipsoidGuardedTypedFold,
              rationalEllipsoidAdaptiveTypedIterate_terminal]
        | some inner =>
            cases inner with
            | none =>
                simp [rationalEllipsoidAdaptiveTypedIterate,
                  rationalEllipsoidAdaptiveTypedTick,
                  rationalEllipsoidAdaptiveCutTrace, h,
                  rationalEllipsoidGuardedTypedFold,
                  rationalEllipsoidAdaptiveTypedIterate_terminal]
            | some cut =>
                have htail := ih
                  (rationalEllipsoidAdaptiveTypedTick A b
                    (some (some ()), (ellipsoid, completed)))
                simp only [rationalEllipsoidAdaptiveTypedIterate,
                  rationalEllipsoidAdaptiveCutTrace,
                  rationalEllipsoidAdaptiveTypedTick,
                  h, ↓reduceIte, List.length_cons] at htail ⊢
                rw [htail]
                simp only [rationalEllipsoidGuardedTypedFold,
                  List.replicate_succ,
                  List.append_assoc, List.singleton_append]
      · have hterminal :=
          rationalEllipsoidAdaptiveTypedIterate_terminal
            A b rest status ellipsoid completed hactive
        simp [rationalEllipsoidAdaptiveTypedIterate,
          rationalEllipsoidAdaptiveTypedTick,
          rationalEllipsoidAdaptiveCutTrace,
          hactive, hterminal,
          rationalEllipsoidGuardedTypedFold]

/-- An adaptive run makes at most one cut per physical clock marker. -/
theorem rationalEllipsoidAdaptiveCutTrace_length_le
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (clock : List Unit)
    (state : RationalEllipsoidAdaptiveTypedState n) :
    (rationalEllipsoidAdaptiveCutTrace A b clock state).length ≤
      clock.length := by
  induction clock generalizing state with
  | nil => simp [rationalEllipsoidAdaptiveCutTrace]
  | cons tick rest ih =>
      cases tick
      rcases state with ⟨status, ⟨ellipsoid, completed⟩⟩
      by_cases hactive : status = some (some ())
      · subst status
        cases h :
            rationalNormalizedFullInequalityInfinityCentralOracleProgram.run
              (CutTraceSource A b, List.ofFn ellipsoid.1) with
        | none => simp [rationalEllipsoidAdaptiveCutTrace, h]
        | some inner =>
            cases inner with
            | none => simp [rationalEllipsoidAdaptiveCutTrace, h]
            | some cut =>
                simpa [rationalEllipsoidAdaptiveCutTrace, h] using
                  Nat.succ_le_succ
                    (ih (rationalEllipsoidAdaptiveTypedTick A b
                      (some (some ()), (ellipsoid, completed))))
      · simp [rationalEllipsoidAdaptiveCutTrace, hactive]

/-- Every normal in the adaptive cut trace is nonzero. -/
theorem rationalEllipsoidAdaptiveCutTrace_nonzero
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (clock : List Unit)
    (state : RationalEllipsoidAdaptiveTypedState n) :
    ∀ normal ∈ rationalEllipsoidAdaptiveCutTrace A b clock state,
      ∃ index : Fin n, normal index ≠ 0 := by
  induction clock generalizing state with
  | nil => simp [rationalEllipsoidAdaptiveCutTrace]
  | cons tick rest ih =>
      cases tick
      rcases state with ⟨status, ⟨ellipsoid, completed⟩⟩
      by_cases hactive : status = some (some ())
      · subst status
        cases h :
            rationalNormalizedFullInequalityInfinityCentralOracleProgram.run
              (CutTraceSource A b, List.ofFn ellipsoid.1) with
        | none =>
            simp [rationalEllipsoidAdaptiveCutTrace, h]
        | some inner =>
            cases inner with
            | none =>
                simp [rationalEllipsoidAdaptiveCutTrace, h]
            | some cut =>
                obtain ⟨coefficients, hcoeff, _, _, ⟨index, hunit⟩⟩ :=
                  rationalNormalizedFullInequalityInfinityCentralOracleProgram_cut_shape
                    A b ellipsoid.1 cut h
                have hhead :
                    ∃ index : Fin n,
                      cut.1[index.val]! ≠ 0 := by
                  have hcoeffne : coefficients index ≠ 0 := by
                    intro hz
                    simp [hz] at hunit
                  refine ⟨index, ?_⟩
                  simpa [hcoeff] using hcoeffne
                intro normal hmem
                have hmem' :
                    normal = (fun index : Fin n =>
                      cut.1[index.val]!) ∨
                    normal ∈
                      rationalEllipsoidAdaptiveCutTrace A b rest
                        (rationalEllipsoidAdaptiveTypedTick A b
                          (some (some ()), (ellipsoid, completed))) := by
                  simpa [rationalEllipsoidAdaptiveCutTrace, h] using hmem
                rcases hmem' with rfl | htail
                · exact hhead
                · exact ih _ normal htail
      · simp [rationalEllipsoidAdaptiveCutTrace, hactive]

end SymPlGH.Bridge
