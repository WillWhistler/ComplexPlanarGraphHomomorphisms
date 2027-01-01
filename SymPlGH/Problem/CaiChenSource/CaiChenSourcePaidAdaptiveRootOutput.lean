module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidAdaptiveCertifiedState
public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidSuccessorRootCoverage
public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalCertifiedRootOutput

/-!
# Exact weighted root of a source-paid successor search

The root invariant is stated over the packet-stack source and the
actual mutable physical state. It carries an exact weighted root row
when the call stack is empty. A completed root gives a complete ray
table; during the search the registry may still be provisional.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

/-- The source-paid physical stack's empty return is the exact
weighted root row at the split selected by the stored stack. -/
def IsExactSourcePaidAdaptiveRootOutput
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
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
      operation) : Prop :=
  IsExactAdaptivePhysicalRootOutput P L
    (source.val.1, source.val.2.length) hcount
    (((source.val.1, source.val.2.length),
      (markers, rows)), state.2)

/-- The source-paid initializer is root-exact for every genuine
lower Mal'tsev support frame, including an empty frame. -/
theorem sourcePaidAdaptiveInitialStateProgram_rootExact
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (source : SourcePaidPacketStackSource P L fallback operation)
    (hcount :
      (sourcePaidSuccessorPrefixArity P L fallback operation
        source + 1) + source.val.2.length =
          source.val.1.val.variableCount)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (hframe : MalTsevFrame
      (SourcePaidSuccessorRowSupported P L fallback operation
        source)
      (fun tuple => List.ofFn tuple ∈ rows)) :
    IsExactSourcePaidAdaptiveRootOutput P L fallback
      operation source hcount markers rows
      ((sourcePaidAdaptiveInitialStateProgram P L fallback
        operation).run (source, (markers, rows))) := by
  simpa only [IsExactSourcePaidAdaptiveRootOutput,
    SourcePaidSuccessorRowSupported,
    sourcePaidSuccessorRowValue,
    sourcePaidAdaptiveInitialStateProgram_run,
    publicAdaptivePhysicalInitialStateProgram_run] using
    publicAdaptivePhysicalInitialStateProgram_rootExact P L
      (source.val.1, source.val.2.length) hcount
      markers rows hframe

/-- A finished exact root yields complete supported-ray coverage
for the successor marginal. The table is extracted from the actual
printed registry, rather than supplied to the search. -/
theorem IsExactSourcePaidAdaptiveRootOutput.complete_table
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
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
  exact sourcePaidSuccessorRegistry_completeTable_of_exactRoot
    P L hfinite fallback operation source hcount
    registry state.2.2.2 hexact

end SymPlGH.Problem.CaiChen
