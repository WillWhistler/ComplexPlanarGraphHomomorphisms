module

public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOFixedSplitCertifiedController
public import SymPlGH.Problem.CaiChenFixed.CaiChenFixedSplitCertifiedAction

/-!
Certified states of the physical step program emit certified actions under the paper's purified BO
hypothesis.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Under the paper's Block Orthogonality, a certified state of the physical step program emits a
    certified action. -/
theorem publicAdaptivePhysicalStepProgram_certified_action_at_of_paperBO
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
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
        state)
    (hnonempty : state.2.2.1.1 ≠ []) :
    ∃ calls misses,
      AdaptivePhysicalAction d
        (originalMarginalPrefixArity P L base)
        state.2.2
        ((publicAdaptivePhysicalStepProgram
          P L default operation scalar).run state).2.2
        calls misses := by
  rcases state with
    ⟨source, ⟨printed,
      ⟨⟨stack, cache⟩, lastRow⟩⟩⟩
  have hsource : source =
      (base, (markers, rows)) := hstate.1
  subst source
  cases stack with
  | nil => exact False.elim (hnonempty rfl)
  | cons frame rest =>
      cases hflag : frame.1 with
      | true =>
          exact publicAdaptivePhysicalStepProgram_certified_entered_action
            P L default operation scalar base hcount
            markers rows printed frame rest cache lastRow
            hstate hflag
      | false =>
          have hpost :=
            publicAdaptivePhysicalStepProgram_certified_at_of_paperBO
              P L hBO default operation hmalTsev scalar
              base hcount hscalar hpreserves markers hlen
              rows hrows hframe _ hstate
          by_cases hterminal :
              frame.2.1.length = markers.length
          · obtain ⟨misses, haction⟩ :=
              publicAdaptivePhysicalStepProgram_certified_terminal_action
                P L default operation scalar base hcount
                markers hlen rows printed frame rest cache
                lastRow hstate hflag hterminal hpost
            exact ⟨1, misses, haction⟩
          · exact ⟨1, 0,
              publicAdaptivePhysicalStepProgram_certified_nonterminal_action
                P L default operation scalar base hcount
                markers rows printed frame rest cache
                lastRow hflag hterminal hpost⟩

end SymPlGH.Problem.CaiChen
