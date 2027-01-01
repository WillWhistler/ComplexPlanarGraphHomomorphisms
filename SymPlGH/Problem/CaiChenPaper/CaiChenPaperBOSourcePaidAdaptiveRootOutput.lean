module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidAdaptiveRootOutput
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOSourcePaidSuccessorRootCoverage

/-!
# Exact root coverage under paper BO

The completed physical root has the same exact-return invariant as
the ordinary source-paid search. Paper BO supplies the ray capacity
needed to turn its printed registry into a complete table.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Under block orthogonality, an exact root output gives a complete table. -/
theorem IsExactSourcePaidAdaptiveRootOutput.completeTable_of_paperBO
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
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (state : SourcePaidAdaptivePhysicalFullState P L fallback
      operation)
    (hroot : IsExactSourcePaidAdaptiveRootOutput P L fallback
      operation source hcount markers rows state)
    (hdone : state.2.2.1.1 = []) :
    IsCompleteRayClassTable P
      (sourcePaidSuccessorPrefixArity P L fallback operation)
      (SourcePaidSuccessorRowSupported P L fallback operation)
      (sourcePaidSuccessorRowValue P L fallback operation)
      (source, state.2.1) := by
  obtain ⟨registry, hprinted, hexact⟩ := hroot hdone
  rw [hprinted]
  exact sourcePaidSuccessorRegistry_completeTable_of_exactRoot_of_paperBO
    P L hBO fallback operation source hcount registry
    state.2.2.2 hexact

end SymPlGH.Problem.CaiChen
