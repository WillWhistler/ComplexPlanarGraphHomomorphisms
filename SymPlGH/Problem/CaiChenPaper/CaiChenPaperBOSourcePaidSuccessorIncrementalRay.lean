module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidSuccessorIncrementalRay
public import SymPlGH.Problem.CaiChen.CaiChenRayBoundRegistryTransition

/-!
# Stack-aware incremental ray under paper BO

A supported successor row is registered with a physical `Fin d`
name by the same fixed row machine, using paper-BO ray capacity.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Under block orthogonality, on a nonzero row the incremental ray program returns the registry
    after registering the row and the registered label. -/
theorem sourcePaidSuccessorIncrementalRayProgram_typed_of_paperBO
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (capConstant capExponent : ℕ)
    (hexact : ∀ (source : SourcePaidPacketStackSource P L
          fallback operation)
        (pre : List (Fin d)),
      (pre.length + 1) + source.val.2.length =
        source.val.1.val.variableCount →
      (sourcePaidSuccessorRowProgram P L fallback operation
        capConstant capExponent).run (source, pre) =
        List.ofFn (fun colour : Fin d =>
          suffixMarginal (rawListWeight L source.val.1)
            source.val.2.length (pre ++ [colour])))
    (source : SourcePaidPacketStackSource P L fallback operation)
    (hcount :
      (sourcePaidSuccessorPrefixArity P L fallback operation
        source + 1) + source.val.2.length =
          source.val.1.val.variableCount)
    (registry : ActualMarginalRayRegistry P
      (originalSplitMarginal P L
        (source.val.1, source.val.2.length) hcount))
    (pre : Fin (sourcePaidSuccessorPrefixArity P L fallback
      operation source) → Fin d)
    (hnonzero : nonplanarRowVector
      (originalSplitMarginal P L
        (source.val.1, source.val.2.length) hcount)
      pre ≠ 0) :
    (sourcePaidSuccessorIncrementalRayProgram P L fallback
      operation capConstant capExponent).run
        ((source, registry.rows.map List.ofFn), List.ofFn pre) =
      (((registry.registerOfPaperBO P L hBO
        (originalSplitMarginal P L
          (source.val.1, source.val.2.length) hcount)
        (originalSplitMarginal_realizable P L
          (source.val.1, source.val.2.length) hcount)
        pre hnonzero).1.rows.map List.ofFn),
        (registry.registerOfPaperBO P L hBO
          (originalSplitMarginal P L
            (source.val.1, source.val.2.length) hcount)
          (originalSplitMarginal_realizable P L
            (source.val.1, source.val.2.length) hcount)
          pre hnonzero).2.val) := by
  have hrow := originalSplitMarginal_row P L
    (source.val.1, source.val.2.length) hcount pre
  have hsupport : SourcePaidSuccessorRowSupported P L fallback
      operation source pre := by
    change originalMarginalRowValue P L
      (source.val.1, source.val.2.length) pre ≠ 0
    rw [hrow]
    exact hnonzero
  rw [sourcePaidSuccessorIncrementalRayProgram_exact P L
    fallback operation capConstant capExponent hexact
      source (registry.rows.map List.ofFn) pre hsupport]
  dsimp only [sourcePaidSuccessorRowValue]
  rw [originalSplitMarginal_row P L
    (source.val.1, source.val.2.length) hcount pre]
  exact registry.registerOfPaperBO_run P L hBO
    (originalSplitMarginal P L
      (source.val.1, source.val.2.length) hcount)
    (originalSplitMarginal_realizable P L
      (source.val.1, source.val.2.length) hcount)
    pre hnonzero

end SymPlGH.Problem.CaiChen
