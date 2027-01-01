module

public import SymPlGH.Problem.CaiChenFixed.CaiChenFixedSplitScalarQuery
public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalFreshQuery

/-!
A supported guarded prefix query that misses the physical cache creates a fresh support frame.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- A supported guarded query that misses the physical cache creates
the semantic witness needed by subsequent entered-frame finalization.
The registry update is append-only. -/
theorem publicAdaptiveGuardedPrefixQueryProgram_fresh_frame_of_miss_at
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
      (originalMarginalPrefixArity P L base + 1) + base.2 =
        base.1.val.variableCount)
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
    (pre : List (Fin d))
    (target : Fin
      (originalMarginalPrefixArity P L base) → Fin d)
    (hsupported : OriginalMarginalRowSupported
      P L base target)
    (hpre : (List.ofFn target).take pre.length = pre)
    (cache : List (List (List (Fin d))))
    (registry : ActualMarginalRayRegistry P
      (originalSplitMarginal P L base hcount))
    (frame : PhysicalTypeStackFrame d)
    (hframePre : frame.2.1 = pre)
    (hsome :
      (publicAdaptivePhysicalExtensionProgram
        P L default operation).run
          (((base, ((markers, rows), pre)), cache),
            registry.rows.map List.ofFn) ≠ none)
    (hmiss :
      ((publicAdaptiveGuardedPrefixQueryProgram
        P L default operation scalar).run
          (((base, ((markers, rows), pre)), cache),
            registry.rows.map List.ofFn)).2.2.2 = none) :
    ∃ updated : ActualMarginalRayRegistry P
        (originalSplitMarginal P L base hcount),
      ((publicAdaptiveGuardedPrefixQueryProgram
        P L default operation scalar).run
          (((base, ((markers, rows), pre)), cache),
            registry.rows.map List.ofFn)).2.1 =
          updated.rows.map List.ofFn ∧
      registry.rows <+: updated.rows ∧
      IsFreshAdaptiveFrame P
        (originalSplitMarginal P L base hcount)
        updated cache frame := by
  let f := originalSplitMarginal P L base hcount
  have hguard :=
    publicAdaptiveGuardedPrefixQueryProgram_supported
      P L default operation scalar
        (((base, ((markers, rows), pre)), cache),
          registry.rows.map List.ofFn) hsome
  obtain ⟨fullRow, tuple, htuple, hquery,
    hprinted, hfullPre⟩ :=
    adaptiveMarginalPrefixTypeQueryProgram_typedAt
      P L hfinite default operation hmalTsev
      scalar base hcount hscalar hpreserves
      markers hlen rows hrows hframe pre target
      hsupported hpre cache registry
  let updated := registry.register P L hfinite f
    (originalSplitMarginal_realizable P L base hcount)
    tuple htuple
  have hlookup :
      (firstCachedTypeProgram d).run
        (updated.2,
          cache[frame.2.1.length]?.getD []) = none := by
    rw [hguard, hquery] at hmiss
    simpa only [updated, hframePre] using hmiss
  have htuplePre :
      (List.ofFn tuple).take frame.2.1.length =
        frame.2.1 := by
    rw [hframePre]
    simpa only [hprinted] using hfullPre
  have hfresh : IsFreshAdaptiveFrame P f
      updated.1 cache frame :=
    IsFreshAdaptiveFrame.of_lookup_miss
      P f updated.1 cache frame updated.2
      (registry.register_index_lt_rows P L hfinite f
        (originalSplitMarginal_realizable P L base hcount)
        tuple htuple)
      tuple htuple htuplePre
      (registry.register_selected P L hfinite f
        (originalSplitMarginal_realizable P L base hcount)
        tuple htuple)
      hlookup
  refine ⟨updated.1, ?_, ?_, hfresh⟩
  · rw [hguard, hquery]
  · exact registry.rows_prefix_register P L hfinite f
      (originalSplitMarginal_realizable P L base hcount)
      tuple htuple


end SymPlGH.Problem.CaiChen
