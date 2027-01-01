module

public import SymPlGH.Problem.CaiChenFixed.CaiChenFixedSplitCacheHit
public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalCertifiedTerminalReturn
/-!
# Guarded terminal cache hits at one fixed marginal split

The physical guard avoids a numeric query on unsupported prefixes.
On supported prefixes, a hit of the exact partial cache returns its
complete weighted type using only the current split's scalar client.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- A supported guarded cache hit has an exact type row and an
append-only registry at one fixed split. -/
theorem publicAdaptiveGuardedPrefixQueryProgram_exact_cache_hit_at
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
    (hsupported : OriginalMarginalRowSupported P L base target)
    (hpre : (List.ofFn target).take pre.length = pre)
    (cache : List (List (List (Fin d))))
    (registry : ActualMarginalRayRegistry P
      (originalSplitMarginal P L base hcount))
    (hcache : IsExactAdaptiveTypeCache P
      (originalSplitMarginal P L base hcount)
      registry cache)
    (hsome :
      (publicAdaptivePhysicalExtensionProgram
        P L default operation).run
          (((base, ((markers, rows), pre)), cache),
            registry.rows.map List.ofFn) ≠ none)
    (names : List (Fin d))
    (hhit :
      ((publicAdaptiveGuardedPrefixQueryProgram
        P L default operation scalar).run
          (((base, ((markers, rows), pre)), cache),
            registry.rows.map List.ofFn)).2.2.2 =
              some names) :
    ∃ updated : ActualMarginalRayRegistry P
        (originalSplitMarginal P L base hcount),
      ((publicAdaptiveGuardedPrefixQueryProgram
        P L default operation scalar).run
          (((base, ((markers, rows), pre)), cache),
            registry.rows.map List.ofFn)).2.1 =
          updated.rows.map List.ofFn ∧
      registry.rows <+: updated.rows ∧
      IsExactAdaptiveTypeRow P
        (originalSplitMarginal P L base hcount)
        updated pre names ∧
      names.Nodup := by
  have hrun :=
    publicAdaptiveGuardedPrefixQueryProgram_supported
      P L default operation scalar
        (((base, ((markers, rows), pre)), cache),
          registry.rows.map List.ofFn) hsome
  rw [hrun] at hhit ⊢
  exact adaptiveMarginalPrefixTypeQueryProgram_exact_cache_hit_at
    P L hfinite default operation hmalTsev
      scalar base hcount hscalar hpreserves
      markers hlen rows hrows hframe pre
      target hsupported hpre cache registry
      hcache names hhit

/-- A terminal cache hit preserves the certified physical state with
scalar exactness only at the fixed source split. -/
theorem publicAdaptivePhysicalStepProgram_certified_terminal_hit_at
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
    (names : List (Fin d))
    (hhit :
      ((publicAdaptiveGuardedPrefixQueryProgram
        P L default operation scalar).run
          (((base, ((markers, rows), frame.2.1)),
            cache), registry.rows.map List.ofFn)).2.2.2 =
              some names) :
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
  have hsome : (publicAdaptivePhysicalExtensionProgram
      P L default operation).run source ≠ none := by
    intro hnone
    have hfalse :=
      publicAdaptiveGuardedPrefixQueryProgram_unsupported
        P L default operation scalar source hnone
    rw [hfalse] at hhit
    cases hhit
  have hpreLength : frame.2.1.length ≤
      originalMarginalPrefixArity P L base :=
    (hexact.2.2.2 frame (by simp)).1
  obtain ⟨target, hsupport, hpre⟩ :=
    publicAdaptivePhysicalExtensionProgram_supported_target
      P L default operation hmalTsev base hpreserves
      markers hlen rows hrows hframe frame.2.1
      hpreLength cache (registry.rows.map List.ofFn)
      hsome
  obtain ⟨updated, hprinted, hprefix,
    hrowExact, hrowNodup⟩ :=
    publicAdaptiveGuardedPrefixQueryProgram_exact_cache_hit_at
      P L hfinite default operation hmalTsev scalar
      base hcount hscalar hpreserves markers hlen
      rows hrows hframe frame.2.1 target hsupport
      hpre cache registry hexact.2.1 hsome names hhit
  have hguardQuery :=
    publicAdaptiveGuardedPrefixQueryProgram_supported
      P L default operation scalar source hsome
  have hnumericHit :
      ((adaptiveMarginalPrefixTypeQueryProgram
        P L default operation scalar).run source).2.2.2 =
          some names := by
    rw [hguardQuery] at hhit
    exact hhit
  have hnumericRegistry :
      ((adaptiveMarginalPrefixTypeQueryProgram
        P L default operation scalar).run source).2.1 =
          updated.rows.map List.ofFn := by
    rw [hguardQuery] at hprinted
    exact hprinted
  cases hphysical : (publicAdaptivePhysicalExtensionProgram
      P L default operation).run source with
  | none => exact False.elim (hsome hphysical)
  | some fullRow =>
      have hprefixRun :
          (prefixExtensionProgram d default operation).run
            ((markers, rows), frame.2.1) =
              some fullRow := by
        change (prefixExtensionProgram d default operation).run
          ((markers, rows), frame.2.1) =
            some fullRow at hphysical
        exact hphysical
      have hextension :
          ((adaptiveMarginalPrefixTypeQueryProgram
            P L default operation scalar).run source).1 =
              some fullRow := by
        rw [adaptiveMarginalPrefixTypeQueryProgram_run]
        exact hprefixRun
      have hresolver :=
        publicAdaptiveTerminalResolvedQueryProgram_hit
          P L default source
          ((adaptiveMarginalPrefixTypeQueryProgram
            P L default operation scalar).run source)
          fullRow names hextension hnumericHit
      have hresolved :
          (publicAdaptiveTerminalGuardedProgram
            P L default operation scalar).run source =
            (updated.rows.map List.ofFn,
              (cache, names)) := by
        rw [publicAdaptiveTerminalGuardedProgram_run_supported
          P L default operation scalar source hsome,
          hresolver.1]
        exact congrArg
          (fun printed => (printed, (cache, names)))
          hnumericRegistry
      exact publicAdaptivePhysicalStepProgram_certified_terminal_return
        P L default operation scalar base hcount markers rows
        registry updated hprefix frame rest cache lastRow
        names hexact hfresh haligned hdepth hnonterminal
        hflag hterminal hresolved hrowExact hrowNodup

end SymPlGH.Problem.CaiChen
