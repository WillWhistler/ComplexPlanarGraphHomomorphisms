module

public import SymPlGH.Reduction.StructuredAdaptiveGuardedPrograms

/-!
# Costed adaptive oracle substitution under explicit polynomial bounds

The replay, next-query and final-recovery machines are constructed
from standard-TM2 programs. One source-paid cap protects the
replay on malformed histories. The three remaining hypotheses bound
genuine replay prefixes, final query batches and final answer traces
by fixed polynomials in the source word.
-/

@[expose] public section

namespace SymPlGH.Reduction.Exact

open SymPlGH
open SymPlGH.Complexity.Structured

variable {Source Middle Last SourceValue MiddleValue LastValue : Type}
variable {sourceEncoding : BitEncoding Source}
variable {middleEncoding : BitEncoding Middle}
variable {lastEncoding : BitEncoding Last}
variable {sourceValueEncoding : BitEncoding SourceValue}
variable {middleValueEncoding : BitEncoding MiddleValue}
variable {lastValueEncoding : BitEncoding LastValue}
variable {source : Source → SourceValue}
variable {middle : Middle → MiddleValue}
variable {last : Last → LastValue}

/-- Only polynomial size bounds remain as hypotheses for the generic
costed adaptive substitution compiler. All three bounds concern the
actual oracle path; malformed histories are handled by the cap. -/
structure GuardedAdaptiveCompositionBounds
    (outer : StructuredAdaptiveFiniteQuery
      sourceEncoding middleEncoding sourceValueEncoding
      middleValueEncoding source middle)
    (inner : StructuredFiniteQuery
      middleEncoding lastEncoding middleValueEncoding
      lastValueEncoding middle last) where
  capPolynomial : Polynomial ℕ
  resetSource : Source
  capSafe : ∀ input rounds,
    rounds ≤ outer.roundPolynomial.eval (sourceEncoding.size input) →
    ∀ consumed remaining,
      adaptiveAnswerTrace
        (AdaptiveFiniteQuery.composedNext outer.toAdaptiveFiniteQuery
          inner.toFiniteQuery) last input rounds =
        consumed ++ remaining →
      (prodBitEncoding sourceEncoding
        (listBitEncoding (listBitEncoding middleValueEncoding))).size
          (input, outer.toAdaptiveFiniteQuery.replayHistory
            inner.toFiniteQuery input consumed) ≤
        capPolynomial.eval (sourceEncoding.size input)
  queryBitBound : ∃ bound : Polynomial ℕ, ∀ input rounds,
    rounds < outer.roundPolynomial.eval (sourceEncoding.size input) →
    (optionBitEncoding (listBitEncoding lastEncoding)).size
      ((outer.toAdaptiveFiniteQuery.comp inner.toFiniteQuery).next
        (input,
          adaptiveAnswerTrace
            (outer.toAdaptiveFiniteQuery.comp inner.toFiniteQuery).next
            last input rounds)) ≤
      bound.eval (sourceEncoding.size input)
  responseBitBound : ∃ bound : Polynomial ℕ, ∀ input rounds,
    rounds ≤ outer.roundPolynomial.eval (sourceEncoding.size input) →
    (listBitEncoding (listBitEncoding lastValueEncoding)).size
      (adaptiveAnswerTrace
        (outer.toAdaptiveFiniteQuery.comp inner.toFiniteQuery).next
        last input rounds) ≤
      bound.eval (sourceEncoding.size input)

namespace GuardedAdaptiveCompositionBounds

variable (outer : StructuredAdaptiveFiniteQuery
  sourceEncoding middleEncoding sourceValueEncoding
  middleValueEncoding source middle)
variable (inner : StructuredFiniteQuery
  middleEncoding lastEncoding middleValueEncoding
  lastValueEncoding middle last)
variable (bounds : GuardedAdaptiveCompositionBounds outer inner)

private theorem replay_exact_on_semanticTrace
    (input : Source) (rounds : ℕ)
    (hrounds : rounds ≤
      outer.roundPolynomial.eval (sourceEncoding.size input)) :
    (structuredAdaptiveCappedReplayProgram outer inner
      bounds.capPolynomial bounds.resetSource).run
        (input, adaptiveAnswerTrace
          (outer.toAdaptiveFiniteQuery.comp inner.toFiniteQuery).next
          last input rounds) =
      outer.toAdaptiveFiniteQuery.replayHistory inner.toFiniteQuery input
        (adaptiveAnswerTrace
          (outer.toAdaptiveFiniteQuery.comp inner.toFiniteQuery).next
          last input rounds) := by
  exact structuredAdaptiveCappedReplayProgram_run_of_prefixBound
    outer inner bounds.capPolynomial bounds.resetSource input _
      (bounds.capSafe input rounds hrounds)

theorem next_exact_on_semanticTrace
    (input : Source) (rounds : ℕ)
    (hrounds : rounds ≤
      outer.roundPolynomial.eval (sourceEncoding.size input)) :
    (structuredAdaptiveGuardedNextProgram outer inner
      bounds.capPolynomial bounds.resetSource).run
        (input, adaptiveAnswerTrace
          (outer.toAdaptiveFiniteQuery.comp inner.toFiniteQuery).next
          last input rounds) =
      (outer.toAdaptiveFiniteQuery.comp inner.toFiniteQuery).next
        (input, adaptiveAnswerTrace
          (outer.toAdaptiveFiniteQuery.comp inner.toFiniteQuery).next
          last input rounds) := by
  rw [structuredAdaptiveGuardedNextProgram_run,
    replay_exact_on_semanticTrace outer inner bounds input rounds hrounds]
  rfl

/-- The guarded TM2 strategy and the semantic oracle substitution
see identical answer batches at every genuine round. -/
theorem guardedTrace_eq_semanticTrace
    (input : Source) (rounds : ℕ)
    (hrounds : rounds ≤
      outer.roundPolynomial.eval (sourceEncoding.size input)) :
    adaptiveAnswerTrace
        (structuredAdaptiveGuardedNextProgram outer inner
          bounds.capPolynomial bounds.resetSource).run
        last input rounds =
      adaptiveAnswerTrace
        (outer.toAdaptiveFiniteQuery.comp inner.toFiniteQuery).next
        last input rounds := by
  induction rounds with
  | zero => rfl
  | succ rounds ih =>
      have hprior : rounds ≤
          outer.roundPolynomial.eval (sourceEncoding.size input) := by
        omega
      rw [adaptiveAnswerTrace, adaptiveAnswerTrace, ih hprior]
      dsimp only
      rw [next_exact_on_semanticTrace outer inner bounds input rounds hprior]

theorem recovery_exact_on_semanticTrace
    (input : Source) :
    (structuredAdaptiveGuardedRecoveryProgram outer inner
      bounds.capPolynomial bounds.resetSource).run
        (input, adaptiveAnswerTrace
          (outer.toAdaptiveFiniteQuery.comp inner.toFiniteQuery).next
          last input (outer.rounds input)) =
      (outer.toAdaptiveFiniteQuery.comp inner.toFiniteQuery).recover
        (input, adaptiveAnswerTrace
          (outer.toAdaptiveFiniteQuery.comp inner.toFiniteQuery).next
          last input (outer.rounds input)) := by
  rw [structuredAdaptiveGuardedRecoveryProgram_run,
    replay_exact_on_semanticTrace outer inner bounds input
      (outer.rounds input) (by rw [outer.rounds_eq])]
  rfl

/-- Complete costed adaptive substitution using the guarded
standard-TM2 programs and the three supplied polynomial bounds. -/
noncomputable def compile :
    StructuredAdaptiveFiniteQuery
      sourceEncoding lastEncoding sourceValueEncoding
      lastValueEncoding source last := by
  let nextProgram := structuredAdaptiveGuardedNextProgram outer inner
    bounds.capPolynomial bounds.resetSource
  let recoveryProgram := structuredAdaptiveGuardedRecoveryProgram outer inner
    bounds.capPolynomial bounds.resetSource
  refine {
    toAdaptiveFiniteQuery := {
      next := nextProgram.run
      recover := recoveryProgram.run
      rounds := outer.rounds
      correct := ?_
    }
    roundPolynomial := outer.roundPolynomial
    rounds_eq := outer.rounds_eq
    nextProgram := nextProgram
    nextProgram_run := fun _ => rfl
    recoveryProgram := recoveryProgram
    recoveryProgram_run := fun _ => rfl
    queryBitBound := ?_
    responseBitBound := ?_
  }
  · intro input
    have htrace := guardedTrace_eq_semanticTrace outer inner bounds
      input (outer.rounds input) (by rw [outer.rounds_eq])
    change recoveryProgram.run
      (input, adaptiveAnswerTrace nextProgram.run last input
        (outer.rounds input)) = source input
    rw [htrace]
    exact (recovery_exact_on_semanticTrace outer inner bounds input).trans
      ((outer.toAdaptiveFiniteQuery.comp inner.toFiniteQuery).correct input)
  · obtain ⟨bound, hbound⟩ := bounds.queryBitBound
    refine ⟨bound, ?_⟩
    intro input rounds hrounds
    have hprior : rounds ≤
        outer.roundPolynomial.eval (sourceEncoding.size input) := by omega
    change (optionBitEncoding (listBitEncoding lastEncoding)).size
      (nextProgram.run
        (input, adaptiveAnswerTrace nextProgram.run last input rounds)) ≤ _
    rw [guardedTrace_eq_semanticTrace outer inner bounds
      input rounds hprior,
      next_exact_on_semanticTrace outer inner bounds
        input rounds hprior]
    exact hbound input rounds hrounds
  · obtain ⟨bound, hbound⟩ := bounds.responseBitBound
    refine ⟨bound, ?_⟩
    intro input rounds hrounds
    rw [guardedTrace_eq_semanticTrace outer inner bounds
      input rounds hrounds]
    exact hbound input rounds hrounds

end GuardedAdaptiveCompositionBounds

end SymPlGH.Reduction.Exact
