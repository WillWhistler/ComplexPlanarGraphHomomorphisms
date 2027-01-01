module

public import SymPlGH.Problem.CaiChenFixed.CaiChenFixedSplitCertifiedTerminalMiss
public import SymPlGH.Problem.CaiChenFixed.CaiChenFixedSplitCertifiedTerminalHit
public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalCertifiedTerminalMiss
/-!
Every concrete terminal unentered controller step of the fixed-split scheduler preserves
certification; at suffix zero it is certified by assignment weights.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Every concrete terminal unentered controller step preserves the
certified physical-fold invariant under the checked fixed-language
resources. -/
theorem publicAdaptivePhysicalStepProgram_certified_terminal_at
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
    (printed : List (List P.K))
    (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (cache : List (List (List (Fin d))))
    (lastRow : List (Fin d))
    (hstate : IsCertifiedAdaptivePhysicalFoldState
      P L base hcount markers rows default operation
        ((base, (markers, rows)),
          (printed, ((frame :: rest, cache), lastRow))))
    (hflag : frame.1 = false)
    (hterminal : frame.2.1.length =
      markers.length) :
    IsCertifiedAdaptivePhysicalFoldState
      P L base hcount markers rows default operation
        ((publicAdaptivePhysicalStepProgram
          P L default operation scalar).run
            ((base, (markers, rows)),
              (printed,
                ((frame :: rest, cache), lastRow)))) := by
  obtain ⟨_, registry, hexact, hfresh,
    haligned, hdepth, hnonterminal, _⟩ := hstate
  have hprinted : printed =
      registry.rows.map List.ofFn := hexact.1
  subst printed
  let source :=
    (((base, ((markers, rows), frame.2.1)), cache),
      registry.rows.map List.ofFn)
  cases hphysical : (publicAdaptivePhysicalExtensionProgram
      P L default operation).run source with
  | none =>
      exact publicAdaptivePhysicalStepProgram_certified_terminal_unsupported
        P L default operation hmalTsev scalar base hcount
        hpreserves markers hlen rows hrows hframe registry
        frame rest cache lastRow hexact hfresh haligned
        hdepth hnonterminal hflag hterminal hphysical
  | some fullRow =>
      have hsome :
          (publicAdaptivePhysicalExtensionProgram
            P L default operation).run source ≠ none := by
        rw [hphysical]
        simp
      cases hhit :
          ((publicAdaptiveGuardedPrefixQueryProgram
            P L default operation scalar).run source).2.2.2 with
      | none =>
          exact publicAdaptivePhysicalStepProgram_certified_terminal_miss_at
            P L hfinite default operation hmalTsev scalar
            base hcount hscalar hpreserves markers hlen
            rows hrows hframe registry frame rest cache
            lastRow hexact hfresh haligned hdepth
            hnonterminal hflag hterminal hsome hhit
      | some names =>
          exact publicAdaptivePhysicalStepProgram_certified_terminal_hit_at
            P L hfinite default operation hmalTsev scalar
            base hcount hscalar hpreserves markers hlen
            rows hrows hframe registry frame rest cache
            lastRow hexact hfresh haligned hdepth
            hnonterminal hflag hterminal names hhit

end SymPlGH.Problem.CaiChen
