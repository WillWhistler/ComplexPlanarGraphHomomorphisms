module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidAdaptiveTerminalCertifiedMiss
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOSourcePaidAdaptiveTerminalMissExact

/-!
# Source-paid terminal branch under paper BO

The physical terminal action preserves the exact adaptive state
using the paper-BO ray bound and exact cache query.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Under block orthogonality, a terminal step with a cache miss stays certified. -/
theorem sourcePaidAdaptiveTerminalStepProgram_certified_miss_of_paperBO
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (default : Fin d)
    (hmalTsev : IsMalTsev operation)
    (capConstant capExponent : ℕ)
    (hexactRow : ∀ (source : SourcePaidPacketStackSource P L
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
    (hpreserves : PreservesRelation operation
      (SourcePaidSuccessorRowSupported P L fallback operation
        source))
    (markers : List Unit)
    (hlen : markers.length =
      sourcePaidSuccessorPrefixArity P L fallback operation source)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows, row.length =
      sourcePaidSuccessorPrefixArity P L fallback operation source)
    (hframe : MalTsevFrame
      (SourcePaidSuccessorRowSupported P L fallback operation
        source) (fun tuple => List.ofFn tuple ∈ rows))
    (registry : ActualMarginalRayRegistry P
      (originalSplitMarginal P L
        (source.val.1, source.val.2.length) hcount))
    (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (cache : List (List (List (Fin d))))
    (lastRow : List (Fin d))
    (hexact : IsExactAdaptivePhysicalSearchState P
      (originalSplitMarginal P L
        (source.val.1, source.val.2.length) hcount)
      registry (registry.rows.map List.ofFn,
        ((frame :: rest, cache), lastRow)))
    (hfresh : AreEnteredAdaptiveFramesFresh P
      (originalSplitMarginal P L
        (source.val.1, source.val.2.length) hcount)
      registry cache (frame :: rest))
    (haligned : IsAlignedAdaptivePhysicalStack P
      (originalSplitMarginal P L
        (source.val.1, source.val.2.length) hcount)
      registry
      (fun pre =>
        (physicalPinnedNextValuesProgram d default operation).run
          ((markers, rows), pre))
      (frame :: rest))
    (hdepth : IsDepthExactPhysicalTypeStack (frame :: rest))
    (hnonterminal : AreEnteredPhysicalFramesNonterminal
      (sourcePaidSuccessorPrefixArity P L fallback operation
        source) (frame :: rest))
    (hterminal : frame.2.1.length = markers.length)
    (hsome : (prefixExtensionProgram d default operation).run
      ((markers, rows), frame.2.1) ≠ none)
    (hmiss :
      ((sourcePaidSuccessorGuardedPrefixQueryProgram P L fallback
        operation default capConstant capExponent).run
          (((source, ((markers, rows), frame.2.1)), cache),
            registry.rows.map List.ofFn)).2.2.2 = none) :
    let base : CheckedRawCSP L × ℕ :=
      (source.val.1, source.val.2.length)
    let request : SourcePaidAdaptiveQuerySource P L fallback
        operation :=
      (((source, ((markers, rows), frame.2.1)), cache),
        registry.rows.map List.ofFn)
    IsCertifiedAdaptivePhysicalFoldState P L base hcount
      markers rows default operation
        ((base, (markers, rows)),
          (sourcePaidAdaptiveTerminalStepProgram P L fallback
            operation default capConstant capExponent).run
              (request, rest)) := by
  let base : CheckedRawCSP L × ℕ :=
    (source.val.1, source.val.2.length)
  let request : SourcePaidAdaptiveQuerySource P L fallback
      operation :=
    (((source, ((markers, rows), frame.2.1)), cache),
      registry.rows.map List.ofFn)
  have hpreLength : frame.2.1.length ≤
      sourcePaidSuccessorPrefixArity P L fallback operation
        source := (hexact.2.2.2 frame (by simp)).1
  have hsomeOld :
      (publicAdaptivePhysicalExtensionProgram P L default
        operation).run
          (((base, ((markers, rows), frame.2.1)), cache),
            registry.rows.map List.ofFn) ≠ none := by
    simpa only [publicAdaptivePhysicalExtensionProgram_run]
      using hsome
  obtain ⟨target, hsupport, hpre⟩ :=
    publicAdaptivePhysicalExtensionProgram_supported_target
      P L default operation hmalTsev base hpreserves
      markers hlen rows hrows hframe frame.2.1
      hpreLength cache (registry.rows.map List.ofFn) hsomeOld
  have hpreEq : frame.2.1 = List.ofFn target := by
    have htake : (List.ofFn target).take
        frame.2.1.length = List.ofFn target := by
      have heq : frame.2.1.length =
          (List.ofFn target).length := by
        simp [hterminal, hlen,
          sourcePaidSuccessorPrefixArity, base]
      rw [heq]
      exact List.take_length
    exact hpre.symm.trans htake
  obtain ⟨updated, hshape, hprefix, hcacheUpdated,
    hrowExact, hrowNodup⟩ :=
    sourcePaidAdaptiveTerminalStepProgram_exact_miss_complete_of_frame_paperBO
      P L hBO fallback operation default hmalTsev
      capConstant capExponent hexactRow source hcount hpreserves
      markers hlen rows hrows hframe target hsupport cache
      registry hexact.2.1
      (by rw [hpreEq] at hsome; exact hsome)
      (by rw [hpreEq] at hmiss; exact hmiss) rest
  let answer :=
    (sourcePaidSuccessorGuardedPrefixQueryProgram P L fallback
      operation default capConstant capExponent).run request
  let terminal :=
    (sourcePaidAdaptiveTerminalResultProgram P L fallback
      operation default).run (request, answer)
  let step :=
    (sourcePaidAdaptiveTerminalStepProgram P L fallback
      operation default capConstant capExponent).run
        (request, rest)
  let row := terminal.2.2
  have hstepShape : step =
      (updated.rows.map List.ofFn,
        (((physicalTypeStackReturnProgram d).run (rest, row),
          (insertPhysicalTypeProgram d).run
            ((frame.2.1.length, row), cache)), row)) := by
    dsimp only [step, row, terminal, answer, request]
    rw [hpreEq]
    exact hshape
  have hcacheStep : IsExactAdaptiveTypeCache P
      (originalSplitMarginal P L
        (source.val.1, source.val.2.length) hcount)
      updated step.2.1.2 := by
    dsimp only [step, request]
    rw [hpreEq]
    exact hcacheUpdated
  have hrowStep : IsExactAdaptiveTypeRow P
      (originalSplitMarginal P L
        (source.val.1, source.val.2.length) hcount)
      updated frame.2.1 step.2.2 := by
    dsimp only [step, request]
    rw [hpreEq]
    exact hrowExact
  have hnodupStep : step.2.2.Nodup := by
    dsimp only [step, request]
    rw [hpreEq]
    exact hrowNodup
  have hrowEq : step.2.2 = row := by
    rw [hstepShape]
  have hcacheInserted : IsExactAdaptiveTypeCache P
      (originalSplitMarginal P L
        (source.val.1, source.val.2.length) hcount)
      updated
        ((insertPhysicalTypeProgram d).run
          ((frame.2.1.length, row), cache)) := by
    rw [hstepShape] at hcacheStep
    exact hcacheStep
  have hrowCurrent : IsExactAdaptiveTypeRow P
      (originalSplitMarginal P L
        (source.val.1, source.val.2.length) hcount)
      updated frame.2.1 row := by
    rw [hrowEq] at hrowStep
    exact hrowStep
  have hrowNodup : row.Nodup := by
    rw [hrowEq] at hnodupStep
    exact hnodupStep
  exact sourcePaidAdaptiveTerminalStepProgram_certified_miss_of_exact
    P L fallback operation default capConstant capExponent
    source hcount markers rows registry updated hprefix
    frame rest cache lastRow row hexact hfresh haligned
    hdepth hnonterminal hstepShape hcacheInserted
    hrowCurrent hrowNodup

end SymPlGH.Problem.CaiChen
