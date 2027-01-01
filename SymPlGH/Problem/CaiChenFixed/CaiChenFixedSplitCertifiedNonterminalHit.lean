module

public import SymPlGH.Problem.CaiChenFixed.CaiChenFixedSplitCertifiedTerminalHit
public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalCertifiedNonterminalHit

/-!
Certification is preserved by a nonterminal controller step on a guarded exact-cache hit.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- On a guarded exact-cache hit, the concrete source-carrying
controller returns the complete weighted type and preserves the
certified physical-fold invariant. -/
theorem publicAdaptivePhysicalStepProgram_certified_nonterminal_hit_at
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
    (hnotterminal : frame.2.1.length ≠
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
  cases hquery : (publicAdaptiveGuardedPrefixQueryProgram
      P L default operation scalar).run source with
  | mk full answer =>
      rcases answer with ⟨printed, name, hit⟩
      have hp : printed = updated.rows.map List.ofFn := by
        change ((publicAdaptiveGuardedPrefixQueryProgram
          P L default operation scalar).run source).2.1 =
            updated.rows.map List.ofFn at hprinted
        simpa only [hquery] using hprinted
      have hh : hit = some names := by
        change ((publicAdaptiveGuardedPrefixQueryProgram
          P L default operation scalar).run source).2.2.2 =
            some names at hhit
        simpa only [hquery] using hhit
      subst printed
      subst hit
      exact publicAdaptivePhysicalStepProgram_certified_nonterminal_return
        P L default operation scalar base hcount markers rows
        registry updated hprefix frame rest cache lastRow
        hexact hfresh haligned hdepth hnonterminal
        hflag hnotterminal full name (some names)
        (Or.inr (by simp)) hquery hrowExact hrowNodup

end SymPlGH.Problem.CaiChen
