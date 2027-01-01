module

public import SymPlGH.Problem.CaiChenFixed.CaiChenFixedSplitCertifiedNonterminal
public import SymPlGH.Problem.CaiChenFixed.CaiChenFixedSplitCertifiedTerminal
public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalCertifiedTerminalMiss
/-!
Every concrete source-carrying physical controller step of the Cai-Chen fixed-split scheduler
preserves certification.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Every concrete source-carrying physical controller step
preserves the certified weighted fold invariant. -/
theorem publicAdaptivePhysicalStepProgram_certified_at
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
    (state : PublicAdaptivePhysicalFullState P L)
    (hstate : IsCertifiedAdaptivePhysicalFoldState
      P L base hcount markers rows default operation
        state) :
    IsCertifiedAdaptivePhysicalFoldState
      P L base hcount markers rows default operation
        ((publicAdaptivePhysicalStepProgram
          P L default operation scalar).run state) := by
  rcases state with
    ⟨source, ⟨printed,
      ⟨⟨stack, cache⟩, lastRow⟩⟩⟩
  have hsource : source =
      (base, (markers, rows)) := hstate.1
  subst source
  cases stack with
  | nil =>
      exact publicAdaptivePhysicalStepProgram_certified_empty
        P L default operation scalar base hcount
        markers rows _ hstate rfl
  | cons frame rest =>
      cases hflag : frame.1 with
      | true =>
          cases hpending : frame.2.2.1 with
          | nil =>
              exact publicAdaptivePhysicalStepProgram_certified_entered_final
                P L default operation hmalTsev scalar
                base hcount hpreserves markers hlen rows
                hrows hframe printed frame rest cache
                lastRow hstate hflag hpending
          | cons value remaining =>
              exact publicAdaptivePhysicalStepProgram_certified_entered_pending
                P L default operation scalar base hcount
                markers rows printed frame rest cache
                lastRow hstate hflag value remaining
                hpending
      | false =>
          by_cases hterminal :
              frame.2.1.length = markers.length
          · exact publicAdaptivePhysicalStepProgram_certified_terminal_at
              P L hfinite default operation hmalTsev scalar
              base hcount hscalar hpreserves markers hlen
              rows hrows hframe printed frame rest cache
              lastRow hstate hflag hterminal
          · exact publicAdaptivePhysicalStepProgram_certified_nonterminal_at
              P L hfinite default operation hmalTsev scalar
              base hcount hscalar hpreserves markers hlen
              rows hrows hframe printed frame rest cache
              lastRow hstate hflag hterminal

end SymPlGH.Problem.CaiChen
