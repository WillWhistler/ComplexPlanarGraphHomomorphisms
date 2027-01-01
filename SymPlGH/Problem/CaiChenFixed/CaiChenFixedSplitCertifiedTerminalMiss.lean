module

public import SymPlGH.Problem.CaiChenFixed.CaiChenFixedSplitTerminalMissComplete
public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalCertifiedTerminalMiss
/-!
A checked supported terminal miss preserves certification of the fixed-split scheduler state; at
suffix zero the assignment-weight scalar certifies it.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- The checked supported terminal miss preserves the complete
certified physical-fold invariant. -/
theorem publicAdaptivePhysicalStepProgram_certified_terminal_miss_at
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (base : CheckedRawCSP L × ℕ)
    (hcount :
      (originalMarginalPrefixArity P L base + 1) +
        base.2 = base.1.val.variableCount)
    (hscalar : IsExactOriginalMarginalScalarAt P L scalar base)
    (hpreserves : PreservesRelation operation
      (OriginalMarginalRowSupported P L base))
    (markers : List Unit)
    (hlen : markers.length =
      originalMarginalPrefixArity P L base)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows,
      row.length = originalMarginalPrefixArity P L base)
    (hframe : MalTsevFrame
      (OriginalMarginalRowSupported P L base)
      (fun tuple => List.ofFn tuple ∈ rows))
    (registry : ActualMarginalRayRegistry P
      (originalSplitMarginal P L base hcount))
    (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (cache : List (List (List (Fin d))))
    (lastRow : List (Fin d))
    (hexact : IsExactAdaptivePhysicalSearchState P
      (originalSplitMarginal P L base hcount)
      registry (registry.rows.map List.ofFn,
        ((frame :: rest, cache), lastRow)))
    (hfresh : AreEnteredAdaptiveFramesFresh P
      (originalSplitMarginal P L base hcount)
      registry cache (frame :: rest))
    (haligned : IsAlignedAdaptivePhysicalStack P
      (originalSplitMarginal P L base hcount)
      registry
      (fun pre =>
        (physicalPinnedNextValuesProgram
          d default operation).run
            ((markers, rows), pre))
      (frame :: rest))
    (hdepth : IsDepthExactPhysicalTypeStack
      (frame :: rest))
    (hnonterminal : AreEnteredPhysicalFramesNonterminal
      (originalMarginalPrefixArity P L base)
      (frame :: rest))
    (hflag : frame.1 = false)
    (hterminal : frame.2.1.length =
      markers.length)
    (hsome : (publicAdaptivePhysicalExtensionProgram
      P L default operation).run
        (((base, ((markers, rows), frame.2.1)),
            cache), registry.rows.map List.ofFn) ≠
          none)
    (hmiss :
      ((publicAdaptiveGuardedPrefixQueryProgram
        P L default operation scalar).run
          (((base, ((markers, rows), frame.2.1)),
            cache), registry.rows.map List.ofFn)).2.2.2 =
              none) :
    IsCertifiedAdaptivePhysicalFoldState
      P L base hcount markers rows default operation
        ((publicAdaptivePhysicalStepProgram
          P L default operation scalar).run
            ((base, (markers, rows)),
              (registry.rows.map List.ofFn,
                ((frame :: rest, cache), lastRow)))) := by
  let source :=
    (((base, ((markers, rows), frame.2.1)), cache),
      registry.rows.map List.ofFn)
  have hpreLength : frame.2.1.length ≤
      originalMarginalPrefixArity P L base :=
    (hexact.2.2.2 frame (by simp)).1
  obtain ⟨target, hsupport, hpre⟩ :=
    publicAdaptivePhysicalExtensionProgram_supported_target
      P L default operation hmalTsev base hpreserves
      markers hlen rows hrows hframe frame.2.1
      hpreLength cache (registry.rows.map List.ofFn)
      hsome
  have hpreEq : frame.2.1 = List.ofFn target := by
    have htake :
        (List.ofFn target).take frame.2.1.length =
          List.ofFn target := by
      have heq : frame.2.1.length =
          (List.ofFn target).length := by
        simp [hterminal, hlen]
      rw [heq]
      exact List.take_length
    exact hpre.symm.trans htake
  have hguardQuery :=
    publicAdaptiveGuardedPrefixQueryProgram_supported
      P L default operation scalar source hsome
  have hnumericMiss :
      ((adaptiveMarginalPrefixTypeQueryProgram
        P L default operation scalar).run source).2.2.2 =
          none := by
    rw [hguardQuery] at hmiss
    exact hmiss
  obtain ⟨updated, hshape, hprefix,
    hcacheUpdated, hrowExact, hrowNodup⟩ :=
    publicAdaptiveTerminalResolvedQueryProgram_exact_miss_complete_of_frame_at
      P L hfinite default operation hmalTsev scalar
      base hcount hscalar hpreserves markers hlen
      rows hrows hframe target hsupport cache
      registry hexact.2.1 (by
        simpa only [source, hpreEq] using hnumericMiss)
  let answer :=
    (adaptiveMarginalPrefixTypeQueryProgram
      P L default operation scalar).run source
  let result :=
    (publicAdaptiveTerminalResolvedQueryProgram
      P L default).run (source, answer)
  let row := result.2.2
  have hshapeCurrent :
      result = (updated.rows.map List.ofFn,
        ((insertPhysicalTypeProgram d).run
          ((frame.2.1.length, row), cache), row)) := by
    simpa only [result, row, answer, source, hpreEq]
      using hshape
  have hcacheInserted : IsExactAdaptiveTypeCache P
      (originalSplitMarginal P L base hcount)
      updated
      ((insertPhysicalTypeProgram d).run
        ((frame.2.1.length, row), cache)) := by
    have hcacheCurrent : IsExactAdaptiveTypeCache P
        (originalSplitMarginal P L base hcount)
        updated result.2.1 := by
      simpa only [result, answer, source, hpreEq]
        using hcacheUpdated
    rw [hshapeCurrent] at hcacheCurrent
    exact hcacheCurrent
  have hrowCurrent : IsExactAdaptiveTypeRow P
      (originalSplitMarginal P L base hcount)
      updated frame.2.1 row := by
    simpa only [row, result, answer, source, hpreEq]
      using hrowExact
  have hrowNodupCurrent : row.Nodup := by
    simpa only [row, result, answer, source, hpreEq]
      using hrowNodup
  have hresolved :
      (publicAdaptiveTerminalGuardedProgram
        P L default operation scalar).run source =
        (updated.rows.map List.ofFn,
          ((insertPhysicalTypeProgram d).run
            ((frame.2.1.length, row), cache), row)) := by
    rw [publicAdaptiveTerminalGuardedProgram_run_supported
      P L default operation scalar source hsome]
    exact hshapeCurrent
  exact publicAdaptivePhysicalStepProgram_certified_terminal_miss_of_exact
    P L default operation scalar base hcount markers rows
    registry updated hprefix frame rest cache lastRow row
    hexact hfresh haligned hdepth hnonterminal hflag
    hterminal hresolved hcacheInserted hrowCurrent
    hrowNodupCurrent

end SymPlGH.Problem.CaiChen
