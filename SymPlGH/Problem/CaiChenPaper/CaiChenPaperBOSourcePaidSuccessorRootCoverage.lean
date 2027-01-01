module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidSuccessorRootCoverage
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBORegistryCapacity

/-!
# Complete stack-aware successor table under paper BO

An exact adaptive root covers every supported marginal row. Paper
BO bounds the distinct physical rays by the domain size.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Complexity.Structured

/-- Under block orthogonality, an exact root gives a complete registry table. -/
theorem sourcePaidSuccessorRegistry_completeTable_of_exactRoot_of_paperBO
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (source : SourcePaidPacketStackSource P L fallback operation)
    (hcount :
      (sourcePaidSuccessorPrefixArity P L fallback operation
        source + 1) + source.val.2.length =
          source.val.1.val.variableCount)
    (registry : ActualMarginalRayRegistry P
      (originalSplitMarginal P L
        (source.val.1, source.val.2.length) hcount))
    (names : List (Fin d))
    (hexact : IsExactAdaptiveTypeRow P
      (originalSplitMarginal P L
        (source.val.1, source.val.2.length) hcount)
      registry [] names) :
    IsCompleteRayClassTable P
      (sourcePaidSuccessorPrefixArity P L fallback operation)
      (SourcePaidSuccessorRowSupported P L fallback operation)
      (sourcePaidSuccessorRowValue P L fallback operation)
      (source, registry.rows.map List.ofFn) := by
  exact originalMarginalRegistry_completeTable_of_exactRoot_paperBO
    P L hBO (source.val.1, source.val.2.length) hcount
      registry names hexact

end SymPlGH.Problem.CaiChen
