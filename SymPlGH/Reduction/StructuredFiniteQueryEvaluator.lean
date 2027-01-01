module

public import SymPlGH.Reduction.StructuredFiniteQuery
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Evaluating a costed finite-query reduction

An exact polynomial-time evaluator for the target problem can answer
every query of a structured finite-query reduction. The
framed-list map runs that evaluator on the complete ordered query
row, and the reduction's recovery program produces the source value.
-/

@[expose] public section

namespace SymPlGH.Reduction.Exact

open SymPlGH.Complexity.Structured

variable {Source Target SourceValue TargetValue : Type}
variable {sourceEncoding : BitEncoding Source}
variable {targetEncoding : BitEncoding Target}
variable {sourceValueEncoding : BitEncoding SourceValue}
variable {targetValueEncoding : BitEncoding TargetValue}
variable {source : Source → SourceValue}
variable {target : Target → TargetValue}

/-- A standard-TM2 target evaluator and a structured finite-query
reduction yield a standard-TM2 source evaluator. -/
noncomputable def StructuredFiniteQuery.evaluatorProgram
    (reduction : StructuredFiniteQuery
      sourceEncoding targetEncoding
      sourceValueEncoding targetValueEncoding
      source target)
    (targetEvaluator : Program Target TargetValue
      targetEncoding targetValueEncoding) :
    Program Source SourceValue
      sourceEncoding sourceValueEncoding := by
  let answers :=
    (mapFramedList targetEvaluator).comp reduction.queryProgram
  exact reduction.recoveryProgram.comp
    ((Program.identity sourceEncoding).fanout answers)

/-- Exactness of the constructed evaluator follows directly from
the reduction's ordered transcript equation. -/
theorem StructuredFiniteQuery.evaluatorProgram_correct
    (reduction : StructuredFiniteQuery
      sourceEncoding targetEncoding
      sourceValueEncoding targetValueEncoding
      source target)
    (targetEvaluator : Program Target TargetValue
      targetEncoding targetValueEncoding)
    (htarget : ∀ query, targetEvaluator.run query = target query)
    (input : Source) :
    (reduction.evaluatorProgram targetEvaluator).run input =
      source input := by
  change reduction.recoveryProgram.run
    (input,
      ((mapFramedList targetEvaluator).run
        (reduction.queryProgram.run input))) = source input
  rw [reduction.recoveryProgram_run,
    mapFramedList_run, reduction.queryProgram_run]
  have heval : targetEvaluator.run = target := by
    funext query
    exact htarget query
  rw [heval]
  exact reduction.correct input

end SymPlGH.Reduction.Exact
