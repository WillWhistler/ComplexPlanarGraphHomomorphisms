module

public import SymPlGH.Reduction.StructuredFiniteQuery

/-!
# Postprocessing a structured finite-query source

A costed program applied to the recovered source value gives another
structured finite-query reduction with the same oracle queries.
-/

@[expose] public section

namespace SymPlGH.Reduction.Exact

open SymPlGH.Complexity.Structured

variable {Source Target SourceValue TargetValue NewValue : Type}
variable {sourceEncoding : BitEncoding Source}
variable {targetEncoding : BitEncoding Target}
variable {sourceValueEncoding : BitEncoding SourceValue}
variable {targetValueEncoding : BitEncoding TargetValue}
variable {newValueEncoding : BitEncoding NewValue}
variable {source : Source → SourceValue}
variable {target : Target → TargetValue}

/-- Compose the recovery machine with a program on source values. -/
noncomputable def StructuredFiniteQuery.postprocessSource
    (R : StructuredFiniteQuery sourceEncoding targetEncoding
      sourceValueEncoding targetValueEncoding source target)
    (post : Program SourceValue NewValue
      sourceValueEncoding newValueEncoding) :
    StructuredFiniteQuery sourceEncoding targetEncoding
      newValueEncoding targetValueEncoding
      (fun input => post.run (source input)) target where
  toFiniteQuery := {
    queries := R.queries
    recover := fun input answers => post.run (R.recover input answers)
    correct := by
      intro input
      rw [R.correct input] }
  queryProgram := R.queryProgram
  recoveryProgram := post.comp R.recoveryProgram
  queryProgram_run := R.queryProgram_run
  recoveryProgram_run := by
    intro input
    rw [Program.comp_run, R.recoveryProgram_run]

end SymPlGH.Reduction.Exact
