module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidSuccessorAdaptiveRayQuery
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOSourcePaidSuccessorIncrementalRay

/-!
# Stack-aware adaptive ray query under paper BO

The physical query registers a supported row and returns its bounded
ray name, then checks the existing type cache.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Under block orthogonality, on a nonzero row the adaptive ray query returns the registry after
    registering the row, the registered label, and the first cached type with that label among the
    known types. -/
theorem sourcePaidSuccessorAdaptiveRayQueryProgram_typed_of_paperBO
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (default : Fin d)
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
      pre ≠ 0)
    (known : List (List (Fin d))) :
    let updated := registry.registerOfPaperBO P L hBO
      (originalSplitMarginal P L
        (source.val.1, source.val.2.length) hcount)
      (originalSplitMarginal_realizable P L
        (source.val.1, source.val.2.length) hcount)
      pre hnonzero
    (sourcePaidSuccessorAdaptiveRayQueryProgram P L fallback
      operation default capConstant capExponent).run
        (((source, registry.rows.map List.ofFn),
          List.ofFn pre), known) =
      (updated.1.rows.map List.ofFn,
        (updated.2.val,
          (firstCachedTypeProgram d).run
            (updated.2, known))) := by
  rw [sourcePaidSuccessorAdaptiveRayQueryProgram_run]
  rw [sourcePaidSuccessorIncrementalRayProgram_typed_of_paperBO P L
    hBO fallback operation capConstant capExponent hexact
      source hcount registry pre hnonzero]
  simp only [boundedLabelProgram_of_fin,
    Option.getD_some]

end SymPlGH.Problem.CaiChen
