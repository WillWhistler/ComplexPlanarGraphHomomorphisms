module

public import SymPlGH.Reduction.StructuredFiniteQuery
public import SymPlGH.Complexity.Structured.ProductMap
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Change the answer encodings of a costed finite-query reduction

A fixed exact value may have more than one public bit representation.
The query list is unchanged. Before recovery, every oracle answer is
translated to the original representation; the returned value is then
translated to the requested source representation.
-/

@[expose] public section

namespace SymPlGH.Reduction.Exact

open SymPlGH.Complexity.Structured

variable {Source Target SourceValue TargetValue : Type}
variable {sourceEncoding : BitEncoding Source}
variable {targetEncoding : BitEncoding Target}
variable {sourceValueEncoding newSourceValueEncoding :
  BitEncoding SourceValue}
variable {targetValueEncoding newTargetValueEncoding :
  BitEncoding TargetValue}
variable {source : Source → SourceValue}
variable {target : Target → TargetValue}

/-- Recode only the exact answer channels, with the same finite
queries and semantic recovery. The translators are complete TM2
programs and act as the identity on mathematical values. -/
noncomputable def StructuredFiniteQuery.changeValueEncoding
    (reduction : StructuredFiniteQuery
      sourceEncoding targetEncoding
      sourceValueEncoding targetValueEncoding source target)
    (targetAdapter : Program TargetValue TargetValue
      newTargetValueEncoding targetValueEncoding)
    (sourceAdapter : Program SourceValue SourceValue
      sourceValueEncoding newSourceValueEncoding)
    (htarget : ∀ value, targetAdapter.run value = value)
    (hsource : ∀ value, sourceAdapter.run value = value) :
    StructuredFiniteQuery
      sourceEncoding targetEncoding
      newSourceValueEncoding newTargetValueEncoding source target where
  toFiniteQuery := reduction.toFiniteQuery
  queryProgram := reduction.queryProgram
  recoveryProgram := sourceAdapter.comp
    (reduction.recoveryProgram.comp
      ((mapFramedList targetAdapter).mapSecond sourceEncoding))
  queryProgram_run := reduction.queryProgram_run
  recoveryProgram_run input := by
    change sourceAdapter.run
      (reduction.recoveryProgram.run
        (((mapFramedList targetAdapter).mapSecond sourceEncoding).run
          input)) = reduction.recover input.1 input.2
    rw [Program.mapSecond_run, mapFramedList_run]
    have hlist : input.2.map targetAdapter.run = input.2 := by
      have hfun : targetAdapter.run = id := funext htarget
      simp [hfun]
    rw [hlist, hsource]
    exact reduction.recoveryProgram_run input

end SymPlGH.Reduction.Exact
