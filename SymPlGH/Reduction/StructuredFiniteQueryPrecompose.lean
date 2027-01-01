module

public import SymPlGH.Reduction.StructuredFiniteQuery
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Precompose a costed finite-query reduction with a costed input map

The query list and recovery machine can both read the transformed
source through the same standard TM2 program. This permits a fixed
context to supply the source while only its sample words vary.
-/

@[expose] public section

namespace SymPlGH.Reduction.Exact

open SymPlGH.Complexity.Structured

noncomputable section

variable {Input Source Target SourceValue TargetValue : Type}
variable {inputEncoding : BitEncoding Input}
variable {sourceEncoding : BitEncoding Source}
variable {targetEncoding : BitEncoding Target}
variable {sourceValueEncoding : BitEncoding SourceValue}
variable {targetValueEncoding : BitEncoding TargetValue}
variable {source : Source → SourceValue} {target : Target → TargetValue}

/-- A costed input conversion retains the original finite-query
reduction, including both standard bit-machine programs. -/
def StructuredFiniteQuery.precomposeInput
    (R : StructuredFiniteQuery sourceEncoding targetEncoding
      sourceValueEncoding targetValueEncoding source target)
    (map : Program Input Source inputEncoding sourceEncoding) :
    StructuredFiniteQuery inputEncoding targetEncoding
      sourceValueEncoding targetValueEncoding
      (fun input => source (map.run input)) target := by
  let values := listBitEncoding targetValueEncoding
  let mappedAnswers : Program (Input × List TargetValue)
      (Source × List TargetValue)
      (prodBitEncoding inputEncoding values)
      (prodBitEncoding sourceEncoding values) :=
    ((map.comp (projectFirst inputEncoding values)).fanout
      (projectSecond inputEncoding values))
  exact {
    toFiniteQuery := {
      queries := fun input => R.queries (map.run input)
      recover := fun input answers => R.recover (map.run input) answers
      correct := by intro input; exact R.correct (map.run input) }
    queryProgram := R.queryProgram.comp map
    recoveryProgram := R.recoveryProgram.comp mappedAnswers
    queryProgram_run := by intro input; exact R.queryProgram_run _
    recoveryProgram_run := by
      intro input
      exact R.recoveryProgram_run (map.run input.1, input.2) }

end

end SymPlGH.Reduction.Exact
