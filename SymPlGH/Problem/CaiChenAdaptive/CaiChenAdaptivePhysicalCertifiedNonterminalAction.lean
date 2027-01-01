module

public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalCertifiedEnteredAction

/-!
# Physical action emitted by a nonterminal controller frame

The guarded answer selects return or entry. Certified exactness of
the controller's output pays the rank reserve for entry, so the
physical action proof does not assume a separate reserve bound.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- A certified nonterminal unentered step emits one literal
physical action, with one processed call and zero insertions. -/
theorem publicAdaptivePhysicalStepProgram_certified_nonterminal_action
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
    (rows : List (List (Fin d)))
    (printed : List (List P.K))
    (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (cache : List (List (List (Fin d))))
    (lastRow : List (Fin d))
    (hflag : frame.1 = false)
    (hnotterminal : frame.2.1.length ≠
      markers.length)
    (hpost : IsCertifiedAdaptivePhysicalFoldState
      P L base hcount markers rows default operation
        ((publicAdaptivePhysicalStepProgram
          P L default operation scalar).run
            ((base, (markers, rows)),
              (printed,
                ((frame :: rest, cache), lastRow))))) :
    AdaptivePhysicalAction d
      (originalMarginalPrefixArity P L base)
      ((frame :: rest, cache), lastRow)
      ((publicAdaptivePhysicalStepProgram
        P L default operation scalar).run
          ((base, (markers, rows)),
            (printed,
              ((frame :: rest, cache), lastRow)))).2.2
      1 0 := by
  let state : PublicAdaptivePhysicalFullState P L :=
    ((base, (markers, rows)),
      (printed, ((frame :: rest, cache), lastRow)))
  let source :=
    (((base, ((markers, rows), frame.2.1)), cache),
      printed)
  obtain ⟨_, updated, hexact, _, _, _, _, _⟩ := hpost
  have hreserve :
      adaptivePhysicalSearchReserve
        ((publicAdaptivePhysicalStepProgram
          P L default operation scalar).run state).2.2 ≤
        adaptivePhysicalSearchReserveLimit d
          (originalMarginalPrefixArity P L base) :=
    adaptivePhysicalSearchReserve_le_limit
      P (originalSplitMarginal P L base hcount)
      updated _ hexact.2.1 hexact.2.2
  cases hquery : (publicAdaptiveGuardedPrefixQueryProgram
      P L default operation scalar).run source with
  | mk full answer =>
      rcases answer with ⟨nextPrinted, name, hit⟩
      change (publicAdaptiveGuardedPrefixQueryProgram
        P L default operation scalar).run
          (((base, ((markers, rows), frame.2.1)),
            cache), printed) =
          (full, (nextPrinted, (name, hit))) at hquery
      cases full with
      | none =>
          rw [publicAdaptivePhysicalStepProgram_run_unentered
            P L default operation scalar
              (base, (markers, rows)) printed frame rest
              cache lastRow hflag,
            publicAdaptivePhysicalUnenteredStepProgram_run_top]
          simp only [hnotterminal, decide_false,
            ↓reduceIte,
            publicAdaptivePhysicalNonterminalStepProgram_run,
            hquery, Option.isSome_none,
            Bool.false_eq_true, ↓reduceIte,
            List.drop_one]
          exact .returnWithoutInsert frame rest cache
            lastRow (hit.getD []) hflag
      | some fullRow =>
          cases hit with
          | some names =>
              rw [publicAdaptivePhysicalStepProgram_run_unentered
                P L default operation scalar
                  (base, (markers, rows)) printed frame rest
                  cache lastRow hflag,
                publicAdaptivePhysicalUnenteredStepProgram_run_top]
              simp only [hnotterminal, decide_false,
                ↓reduceIte,
                publicAdaptivePhysicalNonterminalStepProgram_run,
                hquery, Option.isSome_some,
                ↓reduceIte, List.drop_one,
                Option.getD_some]
              exact .returnWithoutInsert frame rest cache
                lastRow names hflag
          | none =>
              let scanned :=
                (physicalPinnedNextValuesProgram
                  d default operation).run
                    ((markers, rows), frame.2.1)
              have hnext : scanned.length ≤ d := by
                simpa only [scanned, Fintype.card_fin] using
                  (physicalPinnedNextValuesProgram_nodup
                  d default operation markers rows
                  frame.2.1).length_le_card
              have hafter :
                  adaptivePhysicalSearchReserve
                    (((physicalTypeStackEnteredFrame frame
                        scanned :: rest, cache), lastRow) :
                      PhysicalTypeSearchState d) ≤
                    adaptivePhysicalSearchReserveLimit d
                      (originalMarginalPrefixArity P L base) := by
                simpa only [state,
                  publicAdaptivePhysicalStepProgram_run_unentered
                    P L default operation scalar
                      (base, (markers, rows)) printed
                      frame rest cache lastRow hflag,
                  publicAdaptivePhysicalUnenteredStepProgram_run_top,
                  hnotterminal, decide_false,
                  ↓reduceIte,
                  publicAdaptivePhysicalNonterminalStepProgram_run,
                  hquery, Option.isSome_some,
                  ↓reduceIte, Option.isSome_none,
                  Bool.false_eq_true,
                  physicalTypeStackEnterFromFrameProgram_run,
                  physicalTypeStackEnterProgram_run,
                  scanned] using hreserve
              rw [publicAdaptivePhysicalStepProgram_run_unentered
                P L default operation scalar
                  (base, (markers, rows)) printed frame rest
                  cache lastRow hflag,
                publicAdaptivePhysicalUnenteredStepProgram_run_top]
              simp only [hnotterminal, decide_false,
                ↓reduceIte,
                publicAdaptivePhysicalNonterminalStepProgram_run,
                hquery, Option.isSome_some,
                ↓reduceIte, Option.isSome_none,
                Bool.false_eq_true,
                physicalTypeStackEnterFromFrameProgram_run]
              exact .enter frame rest cache lastRow
                scanned hflag hnext hafter

end SymPlGH.Problem.CaiChen
