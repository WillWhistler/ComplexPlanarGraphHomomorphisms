module

public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalCertifiedNonterminalAction

/-!
# Physical action emitted by a terminal controller frame

The unsupported and exact-hit branches return without insertion.
The supported miss inserts one singleton type at the terminal cache
level. Certified input and output states pay the insertion index and
rank reserve, respectively.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- A certified terminal unentered step emits one literal physical
action with one processed call and at most one insertion. -/
theorem publicAdaptivePhysicalStepProgram_certified_terminal_action
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (base : CheckedRawCSP L × ℕ)
    (hcount :
      (originalMarginalPrefixArity P L base + 1) +
        base.2 = base.1.val.variableCount)
    (markers : List Unit)
    (hlen : markers.length =
      originalMarginalPrefixArity P L base)
    (rows : List (List (Fin d)))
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
      markers.length)
    (hpost : IsCertifiedAdaptivePhysicalFoldState
      P L base hcount markers rows default operation
        ((publicAdaptivePhysicalStepProgram
          P L default operation scalar).run
            ((base, (markers, rows)),
              (printed,
                ((frame :: rest, cache), lastRow))))) :
    ∃ misses,
      AdaptivePhysicalAction d
        (originalMarginalPrefixArity P L base)
        ((frame :: rest, cache), lastRow)
        ((publicAdaptivePhysicalStepProgram
          P L default operation scalar).run
            ((base, (markers, rows)),
              (printed,
                ((frame :: rest, cache), lastRow)))).2.2
        1 misses := by
  let state : PublicAdaptivePhysicalFullState P L :=
    ((base, (markers, rows)),
      (printed, ((frame :: rest, cache), lastRow)))
  let source :=
    (((base, ((markers, rows), frame.2.1)), cache),
      printed)
  obtain ⟨_, old, hexactOld, _, _, _, _, _⟩ := hstate
  obtain ⟨_, updated, hexact, _, _, _, _, _⟩ := hpost
  have hindex : frame.2.1.length < cache.length := by
    rw [hexactOld.2.1.1, hterminal, hlen]
    omega
  have hreserve :
      adaptivePhysicalSearchReserve
        ((publicAdaptivePhysicalStepProgram
          P L default operation scalar).run state).2.2 ≤
        adaptivePhysicalSearchReserveLimit d
          (originalMarginalPrefixArity P L base) :=
    adaptivePhysicalSearchReserve_le_limit
      P (originalSplitMarginal P L base hcount)
      updated _ hexact.2.1 hexact.2.2
  cases hphysical : (publicAdaptivePhysicalExtensionProgram
      P L default operation).run source with
  | none =>
      have hguard :
          (publicAdaptiveTerminalGuardedProgram
            P L default operation scalar).run source =
            (printed, (cache, [])) := by
        rw [publicAdaptiveTerminalGuardedProgram_run]
        simp [hphysical, source]
      dsimp only [source] at hguard
      rw [publicAdaptivePhysicalStepProgram_run_unentered
        P L default operation scalar
          (base, (markers, rows)) printed frame rest
          cache lastRow hflag,
        publicAdaptivePhysicalUnenteredStepProgram_run_top]
      simp only [hterminal, decide_true, ↓reduceIte,
        publicAdaptivePhysicalTerminalStepProgram_run,
        hguard]
      exact ⟨0, .returnWithoutInsert frame rest cache
        lastRow [] hflag⟩
  | some fullRow =>
      have hsome :
          (publicAdaptivePhysicalExtensionProgram
            P L default operation).run source ≠ none := by
        rw [hphysical]
        simp
      have hguard :=
        publicAdaptiveTerminalGuardedProgram_run_supported
          P L default operation scalar source hsome
      dsimp only [source] at hguard
      have hprefixRun :
          (prefixExtensionProgram d default operation).run
            ((markers, rows), frame.2.1) =
              some fullRow := by
        change (prefixExtensionProgram d default operation).run
          ((markers, rows), frame.2.1) =
            some fullRow at hphysical
        exact hphysical
      have hfirst :
          ((adaptiveMarginalPrefixTypeQueryProgram
            P L default operation scalar).run source).1 =
              some fullRow := by
        rw [adaptiveMarginalPrefixTypeQueryProgram_run]
        exact hprefixRun
      cases hanswer :
          (adaptiveMarginalPrefixTypeQueryProgram
            P L default operation scalar).run source with
      | mk first answer =>
          rcases answer with ⟨nextPrinted, name, hit⟩
          change (adaptiveMarginalPrefixTypeQueryProgram
            P L default operation scalar).run
              (((base, ((markers, rows), frame.2.1)),
                cache), printed) =
                (first, (nextPrinted, (name, hit)))
              at hanswer
          have hfirstEq : first = some fullRow := by
            simpa only [source, hanswer] using hfirst
          subst first
          cases hit with
          | some names =>
              have hhit :
                  ((adaptiveMarginalPrefixTypeQueryProgram
                    P L default operation scalar).run
                      source).2.2.2 = some names := by
                rw [hanswer]
              have hresolved :=
                publicAdaptiveTerminalResolvedQueryProgram_hit
                  P L default source
                  ((adaptiveMarginalPrefixTypeQueryProgram
                    P L default operation scalar).run source)
                  fullRow names hfirst hhit
              dsimp only [source] at hresolved
              rw [publicAdaptivePhysicalStepProgram_run_unentered
                P L default operation scalar
                  (base, (markers, rows)) printed frame rest
                  cache lastRow hflag,
                publicAdaptivePhysicalUnenteredStepProgram_run_top]
              simp only [hterminal, decide_true, ↓reduceIte,
                publicAdaptivePhysicalTerminalStepProgram_run,
                hguard, hresolved.1]
              exact ⟨0, .returnWithoutInsert frame rest
                cache lastRow names hflag⟩
          | none =>
              have hmiss :
                  ((adaptiveMarginalPrefixTypeQueryProgram
                    P L default operation scalar).run
                      source).2.2.2 = none := by
                rw [hanswer]
              have hresolvedMiss :=
                publicAdaptiveTerminalResolvedQueryProgram_miss
                  P L default source
                  ((adaptiveMarginalPrefixTypeQueryProgram
                    P L default operation scalar).run source)
                  hmiss
              dsimp only [source] at hresolvedMiss
              let row : List (Fin d) :=
                [((boundedLabelProgram d).run name).getD
                  default]
              let cache' :=
                (insertPhysicalTypeProgram d).run
                  ((frame.2.1.length, row), cache)
              have hcount : cache'.flatten.length =
                  cache.flatten.length + 1 :=
                insertPhysicalTypeProgram_total_rows_succ
                  d frame.2.1.length row cache hindex
              have hstepRun :
                  ((publicAdaptivePhysicalStepProgram
                    P L default operation scalar).run state).2.2 =
                    (((physicalTypeStackReturnProgram d).run
                      (rest, row), cache'), row) := by
                change ((publicAdaptivePhysicalStepProgram
                  P L default operation scalar).run
                    ((base, (markers, rows)),
                      (printed,
                        ((frame :: rest, cache), lastRow)))).2.2 = _
                rw [publicAdaptivePhysicalStepProgram_run_unentered
                  P L default operation scalar
                    (base, (markers, rows)) printed frame rest
                    cache lastRow hflag,
                  publicAdaptivePhysicalUnenteredStepProgram_run_top]
                simp only [hterminal, decide_true, ↓reduceIte,
                  publicAdaptivePhysicalTerminalStepProgram_run]
                rw [hguard, hresolvedMiss,
                  publicAdaptiveTerminalCacheMissProgram_run,
                  hanswer]
              have hafter :
                  adaptivePhysicalSearchReserve
                    ((((physicalTypeStackReturnProgram d).run
                        (rest, row), cache'), row) :
                      PhysicalTypeSearchState d) ≤
                    adaptivePhysicalSearchReserveLimit d
                      (originalMarginalPrefixArity P L base) := by
                rw [hstepRun] at hreserve
                exact hreserve
              rw [hstepRun]
              exact ⟨1, .terminal frame rest cache cache'
                lastRow row hflag hcount hafter⟩

end SymPlGH.Problem.CaiChen
