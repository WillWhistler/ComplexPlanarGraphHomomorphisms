module

public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOFixedSplitCertifiedBranches
public import SymPlGH.Problem.CaiChenFixed.CaiChenFixedSplitCertifiedController

/-!
# Split-local certified physical controller under paper BO

All four supported branches and the unsupported branches preserve the
certified state using paper Block Orthogonality and exact scalar values
at this split.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Under block orthogonality a terminal step keeps the fold certified. -/
theorem publicAdaptivePhysicalStepProgram_certified_terminal_at_of_paperBO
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
          exact publicAdaptivePhysicalStepProgram_certified_terminal_miss_at_of_paperBO
            P L hBO default operation hmalTsev scalar
            base hcount hscalar hpreserves markers hlen
            rows hrows hframe registry frame rest cache
            lastRow hexact hfresh haligned hdepth
            hnonterminal hflag hterminal hsome hhit
      | some names =>
          exact publicAdaptivePhysicalStepProgram_certified_terminal_hit_at_of_paperBO
            P L hBO default operation hmalTsev scalar
            base hcount hscalar hpreserves markers hlen
            rows hrows hframe registry frame rest cache
            lastRow hexact hfresh haligned hdepth
            hnonterminal hflag hterminal names hhit

/-- Under block orthogonality a nonterminal step keeps the fold certified. -/
theorem publicAdaptivePhysicalStepProgram_certified_nonterminal_at_of_paperBO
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
    (hnotterminal : frame.2.1.length ≠
      markers.length) :
    IsCertifiedAdaptivePhysicalFoldState
      P L base hcount markers rows default operation
        ((publicAdaptivePhysicalStepProgram
          P L default operation scalar).run
            ((base, (markers, rows)),
              (printed,
                ((frame :: rest, cache), lastRow)))) := by
  obtain ⟨_, registry, hexact, hfresh,
    haligned, hdepth, hnonterminal, hlast⟩ := hstate
  have hprinted : printed =
      registry.rows.map List.ofFn := hexact.1
  subst printed
  let source :=
    (((base, ((markers, rows), frame.2.1)), cache),
      registry.rows.map List.ofFn)
  cases hphysical : (publicAdaptivePhysicalExtensionProgram
      P L default operation).run source with
  | none =>
      exact publicAdaptivePhysicalStepProgram_certified_nonterminal_unsupported
        P L default operation hmalTsev scalar base hcount
        hpreserves markers hlen rows hrows hframe registry
        frame rest cache lastRow hexact hfresh haligned
        hdepth hnonterminal hflag hnotterminal hphysical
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
          exact publicAdaptivePhysicalStepProgram_certified_nonterminal_miss_at_of_paperBO
            P L hBO default operation hmalTsev scalar
            base hcount hscalar hpreserves markers hlen
            rows hrows hframe registry frame rest cache
            lastRow hexact hfresh haligned hdepth
            hnonterminal hlast hflag hnotterminal hsome
            hhit
      | some names =>
          exact publicAdaptivePhysicalStepProgram_certified_nonterminal_hit_at_of_paperBO
            P L hBO default operation hmalTsev scalar
            base hcount hscalar hpreserves markers hlen
            rows hrows hframe registry frame rest cache
            lastRow hexact hfresh haligned hdepth
            hnonterminal hflag hnotterminal names hhit

/-- Under the paper's Block Orthogonality, the physical step program sends certified states to
    certified states. -/
theorem publicAdaptivePhysicalStepProgram_certified_at_of_paperBO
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
          · exact publicAdaptivePhysicalStepProgram_certified_terminal_at_of_paperBO
              P L hBO default operation hmalTsev scalar
              base hcount hscalar hpreserves markers hlen
              rows hrows hframe printed frame rest cache
              lastRow hstate hflag hterminal
          · exact publicAdaptivePhysicalStepProgram_certified_nonterminal_at_of_paperBO
              P L hBO default operation hmalTsev scalar
              base hcount hscalar hpreserves markers hlen
              rows hrows hframe printed frame rest cache
              lastRow hstate hflag hterminal

end SymPlGH.Problem.CaiChen
