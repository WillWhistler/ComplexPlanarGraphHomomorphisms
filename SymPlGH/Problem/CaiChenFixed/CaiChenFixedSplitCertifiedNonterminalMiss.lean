module

public import SymPlGH.Problem.CaiChenFixed.CaiChenFixedSplitFreshQuery
public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalCertifiedNonterminalMiss

/-!
Certification is preserved by a nonterminal controller step on a cache miss, using the checked
physical support frame and the exact scalar program.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- The checked physical support frame and exact scalar program
produce the fresh weighted witness required by the concrete
nonterminal miss transition. A partial cache miss is used only to
enter the frame; it is not treated as a complete type row. -/
theorem publicAdaptivePhysicalStepProgram_certified_nonterminal_miss_at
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
    (hlast : lastRow.Nodup)
    (hflag : frame.1 = false)
    (hnotterminal : frame.2.1.length ≠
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
  obtain ⟨updated, hprinted, hprefix, htopFresh⟩ :=
    publicAdaptiveGuardedPrefixQueryProgram_fresh_frame_of_miss_at
      P L hfinite default operation hmalTsev scalar
      base hcount hscalar hpreserves markers hlen rows
      hrows hframe frame.2.1 target hsupport hpre
      cache registry frame rfl hsome hmiss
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
      have hfirst :
          ((publicAdaptiveGuardedPrefixQueryProgram
            P L default operation scalar).run source).1 =
              some fullRow := by
        rw [publicAdaptiveGuardedPrefixQueryProgram_supported
          P L default operation scalar source hsome,
          adaptiveMarginalPrefixTypeQueryProgram_run]
        exact hprefixRun
      let name :=
        ((publicAdaptiveGuardedPrefixQueryProgram
          P L default operation scalar).run source).2.2.1
      have hquery :
          (publicAdaptiveGuardedPrefixQueryProgram
            P L default operation scalar).run source =
            (some fullRow,
              (updated.rows.map List.ofFn, (name, none))) := by
        apply Prod.ext
        · exact hfirst
        · apply Prod.ext
          · exact hprinted
          · apply Prod.ext
            · rfl
            · exact hmiss
      exact publicAdaptivePhysicalStepProgram_certified_nonterminal_miss_of_fresh
        P L default operation scalar base hcount
        markers rows registry updated hprefix frame rest
        cache lastRow fullRow name hexact hfresh haligned
        hdepth hlast hnonterminal hflag hnotterminal
        hlen hquery htopFresh

end SymPlGH.Problem.CaiChen
