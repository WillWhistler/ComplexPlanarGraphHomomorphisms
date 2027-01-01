module

public import SymPlGH.Reduction.StructuredFiniteQuery
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.ProductMap

/-!
# Recode exact values in a finite-query reduction

The query words are unchanged. A costed value conversion is applied to
each oracle answer before recovery, and a second conversion writes the
recovered source value. Both conversions preserve the mathematical value.
-/

@[expose] public section

namespace SymPlGH.Reduction.Exact

open SymPlGH.Complexity.Structured

variable {Source Target SourceValue TargetValue : Type}
variable {sourceEncoding : BitEncoding Source}
variable {targetEncoding : BitEncoding Target}
variable {sourceValueEncoding newSourceValueEncoding : BitEncoding SourceValue}
variable {targetValueEncoding newTargetValueEncoding : BitEncoding TargetValue}
variable {source : Source → SourceValue}
variable {target : Target → TargetValue}

/-- Change both answer codecs using value-preserving standard-TM2
programs, retaining the exact finite-query semantics. -/
noncomputable def StructuredFiniteQuery.recodeValues
    (R : StructuredFiniteQuery sourceEncoding targetEncoding
      sourceValueEncoding targetValueEncoding source target)
    (writeSource : Program SourceValue SourceValue
      sourceValueEncoding newSourceValueEncoding)
    (readTarget : Program TargetValue TargetValue
      newTargetValueEncoding targetValueEncoding)
    (hsource : ∀ value, writeSource.run value = value)
    (htarget : ∀ value, readTarget.run value = value) :
    StructuredFiniteQuery sourceEncoding targetEncoding
      newSourceValueEncoding newTargetValueEncoding source target where
  toFiniteQuery := R.toFiniteQuery
  queryProgram := R.queryProgram
  recoveryProgram :=
    writeSource.comp
      (R.recoveryProgram.comp
        ((mapFramedList readTarget).mapSecond sourceEncoding))
  queryProgram_run := R.queryProgram_run
  recoveryProgram_run
    | (sourceInput, answers) => by
        simp only [Program.comp_run, Program.mapSecond_run,
          mapFramedList_run, R.recoveryProgram_run]
        change writeSource.run
            (R.recover sourceInput (answers.map readTarget.run)) =
          R.recover sourceInput answers
        rw [show answers.map readTarget.run = answers by
          induction answers with
          | nil => rfl
          | cons answer rest ih =>
              simp only [List.map_cons, htarget answer, ih]]
        exact hsource (R.recover sourceInput answers)

end SymPlGH.Reduction.Exact
