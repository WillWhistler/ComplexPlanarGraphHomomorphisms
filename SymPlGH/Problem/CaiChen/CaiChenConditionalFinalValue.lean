module

public import SymPlGH.Problem.CaiChen.CaiChenConditionalFinalStack
public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidAdaptiveBuiltTable
public import SymPlGH.Statement.FieldListSumProgram

/-!
# Exact final value from a runtime packet grammar

At a stack of length one less than the variable count, the next
successor row has empty prefix. Summing its fixed-domain entries
is exactly the checked CSP partition function.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP
open scoped BigOperators

/-- Evaluate a checked CSP with at least two variables from the
runtime packet grammar by one final source-paid successor row and
the presentation's costed field sum. -/
noncomputable def conditionalPositivePartitionProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (grammar : RuntimeIndexedPacketGrammar P L fallback
      operation)
    (reset : CheckedRawCSP L × OriginalMarginalPacketStack P L) :
    Program (BasePacketInput L) P.K
      (basePacketInputEncoding L) P.bitEncoding := by
  let In := basePacketInputEncoding L
  let Source := sourcePaidPacketStackSourceEncoding P L fallback
    operation
  let Prefix := listBitEncoding (finBitEncoding d)
  let source : Program (BasePacketInput L)
      (SourcePaidPacketStackSource P L fallback operation)
      In Source :=
    conditionalFinalPacketSourceProgram P L fallback operation
      grammar reset
  let empty : Program (BasePacketInput L) (List (Fin d))
      In Prefix := constant In Prefix []
  let row := (sourcePaidSuccessorRowProgram P L fallback
    operation
    (sourcePaidAdaptiveFixedRowCapConstant P L fallback
      operation)
    (sourcePaidAdaptiveFixedRowCapExponent P L fallback
      operation)).comp (source.fanout empty)
  exact P.fieldListSum.comp row

/-- The conditional positive partition program sums the successor rows of the conditional final
    packet source. -/
@[simp] theorem conditionalPositivePartitionProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (grammar : RuntimeIndexedPacketGrammar P L fallback
      operation)
    (reset : CheckedRawCSP L × OriginalMarginalPacketStack P L)
    (input : BasePacketInput L) :
    (conditionalPositivePartitionProgram P L fallback operation
      grammar reset).run input =
      ((sourcePaidSuccessorRowProgram P L fallback operation
        (sourcePaidAdaptiveFixedRowCapConstant P L fallback
          operation)
        (sourcePaidAdaptiveFixedRowCapExponent P L fallback
          operation)).run
        ((conditionalFinalPacketSourceProgram P L fallback
          operation grammar reset).run input, [])).sum := by
  rfl

end SymPlGH.Problem.CaiChen
