module

public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOFixedSplitCertifiedAction
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOFixedSplitCertifiedBranches
public import SymPlGH.Problem.CaiChenFixed.CaiChenFixedSplitRootPreservation

/-!
# Root output of the split-local controller under paper BO

Terminal and nonterminal singleton states retain exact root values.
A certified controller step preserves root exactness.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Under block orthogonality a terminal singleton step has exact root output. -/
theorem publicAdaptivePhysicalStepProgram_terminal_singleton_rootExact_at_of_paperBO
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
    (cache : List (List (List (Fin d))))
    (lastRow : List (Fin d))
    (hstate : IsCertifiedAdaptivePhysicalFoldState
      P L base hcount markers rows default operation
        ((base, (markers, rows)),
          (printed, (([frame], cache), lastRow))))
    (hflag : frame.1 = false)
    (hterminal : frame.2.1.length = markers.length) :
    IsExactAdaptivePhysicalRootOutput P L base hcount
      ((publicAdaptivePhysicalStepProgram
        P L default operation scalar).run
          ((base, (markers, rows)),
            (printed, (([frame], cache), lastRow)))) := by
  obtain ⟨_, registry, hexact, _, _, hdepth,
    _, _⟩ := hstate
  have hprinted : printed =
      registry.rows.map List.ofFn := hexact.1
  subst printed
  have hpre : frame.2.1 = [] := by
    have hlenPre : frame.2.1.length = 0 := by
      simp only [IsDepthExactPhysicalTypeStack,
        List.length_singleton] at hdepth
      omega
    exact List.length_eq_zero_iff.mp hlenPre
  let source :=
    (((base, ((markers, rows), frame.2.1)), cache),
      registry.rows.map List.ofFn)
  cases hphysical : (publicAdaptivePhysicalExtensionProgram
      P L default operation).run source with
  | none =>
      have hprefix :
          (prefixExtensionProgram d default operation).run
            ((markers, rows), frame.2.1) = none := by
        simpa only [source,
          publicAdaptivePhysicalExtensionProgram_run]
          using hphysical
      have hresolved :=
        publicAdaptiveTerminalGuardedProgram_exact_unsupported
          P L default operation hmalTsev scalar
          base hcount hpreserves markers hlen rows
          hrows hframe frame.2.1 cache registry hprefix
      have hrow : IsExactAdaptiveTypeRow P
          (originalSplitMarginal P L base hcount)
          registry [] ([] : List (Fin d)) := by
        rw [hresolved.1] at hresolved
        simpa only [hpre] using hresolved.2
      exact publicAdaptivePhysicalStepProgram_terminal_singleton_return_rootExact
        P L default operation scalar base hcount
        markers rows registry registry frame cache cache
        lastRow [] hflag hterminal hresolved.1 hrow
  | some fullRow =>
      have hsome : (publicAdaptivePhysicalExtensionProgram
          P L default operation).run source ≠ none := by
        rw [hphysical]
        simp
      have hpreLength : frame.2.1.length ≤
          originalMarginalPrefixArity P L base :=
        (hexact.2.2.2 frame (by simp)).1
      obtain ⟨target, hsupport, htargetPre⟩ :=
        publicAdaptivePhysicalExtensionProgram_supported_target
          P L default operation hmalTsev base hpreserves
          markers hlen rows hrows hframe frame.2.1
          hpreLength cache (registry.rows.map List.ofFn)
          hsome
      cases hhit :
          ((publicAdaptiveGuardedPrefixQueryProgram
            P L default operation scalar).run source).2.2.2 with
      | some names =>
          obtain ⟨updated, hprintedUpdated, _,
            hrowExact, _⟩ :=
            publicAdaptiveGuardedPrefixQueryProgram_exact_cache_hit_at_of_paperBO
              P L hBO default operation hmalTsev scalar
              base hcount hscalar hpreserves markers hlen
              rows hrows hframe frame.2.1 target hsupport
              htargetPre cache registry hexact.2.1
              hsome names hhit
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
            rw [hguardQuery] at hprintedUpdated
            exact hprintedUpdated
          cases hphysical' : (publicAdaptivePhysicalExtensionProgram
              P L default operation).run source with
          | none => exact False.elim (hsome hphysical')
          | some selected =>
              have hprefixRun :
                  (prefixExtensionProgram d default operation).run
                    ((markers, rows), frame.2.1) =
                      some selected := by
                simpa only [source,
                  publicAdaptivePhysicalExtensionProgram_run]
                  using hphysical'
              have hextension :
                  ((adaptiveMarginalPrefixTypeQueryProgram
                    P L default operation scalar).run source).1 =
                      some selected := by
                rw [adaptiveMarginalPrefixTypeQueryProgram_run]
                exact hprefixRun
              have hresolver :=
                publicAdaptiveTerminalResolvedQueryProgram_hit
                  P L default source
                  ((adaptiveMarginalPrefixTypeQueryProgram
                    P L default operation scalar).run source)
                  selected names hextension hnumericHit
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
              have hrow : IsExactAdaptiveTypeRow P
                  (originalSplitMarginal P L base hcount)
                  updated [] names := by
                simpa only [hpre] using hrowExact
              exact publicAdaptivePhysicalStepProgram_terminal_singleton_return_rootExact
                P L default operation scalar base hcount
                markers rows registry updated frame cache
                cache lastRow names hflag hterminal
                hresolved hrow
      | none =>
          have hpreEq : frame.2.1 = List.ofFn target := by
            have htake :
                (List.ofFn target).take frame.2.1.length =
                  List.ofFn target := by
              have heq : frame.2.1.length =
                  (List.ofFn target).length := by
                simp [hterminal, hlen]
              rw [heq]
              exact List.take_length
            exact htargetPre.symm.trans htake
          have hguardQuery :=
            publicAdaptiveGuardedPrefixQueryProgram_supported
              P L default operation scalar source hsome
          have hnumericMiss :
              ((adaptiveMarginalPrefixTypeQueryProgram
                P L default operation scalar).run source).2.2.2 =
                  none := by
            rw [hguardQuery] at hhit
            exact hhit
          obtain ⟨updated, hshape, _, _,
            hrowExact, _⟩ :=
            publicAdaptiveTerminalResolvedQueryProgram_exact_miss_complete_of_frame_at_paperBO
              P L hBO default operation hmalTsev scalar
              base hcount hscalar hpreserves markers hlen
              rows hrows hframe target hsupport cache
              registry hexact.2.1 (by
                simpa only [source, hpreEq] using hnumericMiss)
          let answer :=
            (adaptiveMarginalPrefixTypeQueryProgram
              P L default operation scalar).run source
          let result :=
            (publicAdaptiveTerminalResolvedQueryProgram
              P L default).run (source, answer)
          let row := result.2.2
          have hshapeCurrent :
              result = (updated.rows.map List.ofFn,
                ((insertPhysicalTypeProgram d).run
                  ((frame.2.1.length, row), cache), row)) := by
            simpa only [result, row, answer, source, hpreEq]
              using hshape
          have hrowCurrent : IsExactAdaptiveTypeRow P
              (originalSplitMarginal P L base hcount)
              updated [] row := by
            have htargetEmpty : List.ofFn target = [] :=
              hpreEq.symm.trans hpre
            rw [htargetEmpty] at hrowExact
            simpa only [row, result, answer, source,
              hpre, htargetEmpty] using hrowExact
          have hresolved :
              (publicAdaptiveTerminalGuardedProgram
                P L default operation scalar).run source =
                (updated.rows.map List.ofFn,
                  ((insertPhysicalTypeProgram d).run
                    ((frame.2.1.length, row), cache), row)) := by
            rw [publicAdaptiveTerminalGuardedProgram_run_supported
              P L default operation scalar source hsome]
            exact hshapeCurrent
          exact publicAdaptivePhysicalStepProgram_terminal_singleton_return_rootExact
            P L default operation scalar base hcount
            markers rows registry updated frame cache
            ((insertPhysicalTypeProgram d).run
              ((frame.2.1.length, row), cache))
            lastRow row hflag hterminal
            hresolved hrowCurrent

/-- Under block orthogonality a nonterminal singleton step has exact root output. -/
theorem publicAdaptivePhysicalStepProgram_nonterminal_singleton_rootExact_at_of_paperBO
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
    (cache : List (List (List (Fin d))))
    (lastRow : List (Fin d))
    (hstate : IsCertifiedAdaptivePhysicalFoldState
      P L base hcount markers rows default operation
        ((base, (markers, rows)),
          (printed, (([frame], cache), lastRow))))
    (hflag : frame.1 = false)
    (hnotterminal : frame.2.1.length ≠ markers.length)
    (hempty :
      ((publicAdaptivePhysicalStepProgram
        P L default operation scalar).run
          ((base, (markers, rows)),
            (printed, (([frame], cache), lastRow)))).2.2.1.1 = []) :
    IsExactAdaptivePhysicalRootOutput P L base hcount
      ((publicAdaptivePhysicalStepProgram
        P L default operation scalar).run
          ((base, (markers, rows)),
            (printed, (([frame], cache), lastRow)))) := by
  obtain ⟨_, registry, hexact, _, _, hdepth,
    _, _⟩ := hstate
  have hprinted : printed =
      registry.rows.map List.ofFn := hexact.1
  subst printed
  have hpre : frame.2.1 = [] := by
    have hlenPre : frame.2.1.length = 0 := by
      simp only [IsDepthExactPhysicalTypeStack,
        List.length_singleton] at hdepth
      omega
    exact List.length_eq_zero_iff.mp hlenPre
  let source :=
    (((base, ((markers, rows), frame.2.1)), cache),
      registry.rows.map List.ofFn)
  cases hphysical : (publicAdaptivePhysicalExtensionProgram
      P L default operation).run source with
  | none =>
      have hunsupported : ∀ tuple : Fin
          (originalMarginalPrefixArity P L base) → Fin d,
          (List.ofFn tuple).take frame.2.1.length =
            frame.2.1 →
          nonplanarRowVector
            (originalSplitMarginal P L base hcount)
            tuple = 0 := by
        intro tuple htuple
        by_contra hnonzero
        have hsupport : OriginalMarginalRowSupported
            P L base tuple := by
          change originalMarginalRowValue P L base tuple ≠ 0
          rw [originalSplitMarginal_row P L base hcount tuple]
          exact hnonzero
        obtain ⟨fullRow, hfullRow⟩ :=
          prefixExtensionProgram_complete
            default operation hmalTsev
            (OriginalMarginalRowSupported P L base)
            hpreserves markers hlen rows hrows
            hframe frame.2.1 tuple hsupport htuple
        rw [← publicAdaptivePhysicalExtensionProgram_run
          P L default operation base (markers, rows)
          frame.2.1 cache
          (registry.rows.map List.ofFn)] at hfullRow
        rw [hphysical] at hfullRow
        cases hfullRow
      have hrow : IsExactAdaptiveTypeRow P
          (originalSplitMarginal P L base hcount)
          registry [] ([] : List (Fin d)) := by
        simpa only [hpre] using
          adaptiveUnsupportedType_exact P
            (originalSplitMarginal P L base hcount)
            registry frame.2.1 hunsupported
      exact publicAdaptivePhysicalStepProgram_nonterminal_singleton_return_rootExact
        P L default operation scalar base hcount
        markers rows registry registry frame cache
        lastRow hflag hnotterminal none 0 none
        (Or.inl rfl)
        (publicAdaptiveGuardedPrefixQueryProgram_unsupported
          P L default operation scalar source hphysical)
        (by simpa using hrow)
  | some fullRow =>
      have hsome : (publicAdaptivePhysicalExtensionProgram
          P L default operation).run source ≠ none := by
        rw [hphysical]
        simp
      have hpreLength : frame.2.1.length ≤
          originalMarginalPrefixArity P L base :=
        (hexact.2.2.2 frame (by simp)).1
      obtain ⟨target, hsupport, htargetPre⟩ :=
        publicAdaptivePhysicalExtensionProgram_supported_target
          P L default operation hmalTsev base hpreserves
          markers hlen rows hrows hframe frame.2.1
          hpreLength cache (registry.rows.map List.ofFn)
          hsome
      cases hhit :
          ((publicAdaptiveGuardedPrefixQueryProgram
            P L default operation scalar).run source).2.2.2 with
      | none =>
          have hfull :
              ((publicAdaptiveGuardedPrefixQueryProgram
                P L default operation scalar).run source).1.isSome =
                  true := by
            rw [publicAdaptiveGuardedPrefixQueryProgram_supported
              P L default operation scalar source hsome,
              adaptiveMarginalPrefixTypeQueryProgram_run]
            have hphysical' :
                (prefixExtensionProgram d default operation).run
                  ((markers, rows), frame.2.1) =
                    some fullRow := by
              simpa only [source,
                publicAdaptivePhysicalExtensionProgram_run]
                using hphysical
            simp only [hphysical', Option.isSome_some]
          cases hquery : (publicAdaptiveGuardedPrefixQueryProgram
              P L default operation scalar).run source with
          | mk full answer =>
            rcases answer with ⟨printed, name, hit⟩
            have hh : hit = none := by
              simpa only [hquery] using hhit
            have hf : full.isSome = true := by
              simpa only [hquery] using hfull
            subst hit
            cases full with
            | none => cases hf
            | some selected =>
              have hrun :
                  (publicAdaptivePhysicalNonterminalStepProgram
                    P L default operation scalar).run
                      (source, ([frame], lastRow)) =
                    (printed,
                      (((physicalTypeStackEnterFromFrameProgram
                        d default operation).run
                          ((markers, rows), [frame]),
                        cache), lastRow)) := by
                rw [publicAdaptivePhysicalNonterminalStepProgram_run,
                  hquery]
                simp [source]
              rw [publicAdaptivePhysicalStepProgram_run_unentered
                P L default operation scalar
                  (base, (markers, rows))
                  (registry.rows.map List.ofFn) frame []
                  cache lastRow hflag,
                publicAdaptivePhysicalUnenteredStepProgram_run_top]
                at hempty
              simp only [hnotterminal, decide_false]
                at hempty
              rw [hrun] at hempty
              simp [physicalTypeStackEnterFromFrameProgram_run]
                at hempty
      | some names =>
          obtain ⟨updated, hprinted, _,
            hrowExact, _⟩ :=
            publicAdaptiveGuardedPrefixQueryProgram_exact_cache_hit_at_of_paperBO
              P L hBO default operation hmalTsev scalar
              base hcount hscalar hpreserves markers hlen
              rows hrows hframe frame.2.1 target hsupport
              htargetPre cache registry hexact.2.1
              hsome names hhit
          have hrow : IsExactAdaptiveTypeRow P
              (originalSplitMarginal P L base hcount)
              updated [] names := by
            simpa only [hpre] using hrowExact
          cases hquery : (publicAdaptiveGuardedPrefixQueryProgram
              P L default operation scalar).run source with
          | mk full answer =>
              rcases answer with ⟨printed, name, hit⟩
              have hp : printed =
                  updated.rows.map List.ofFn := by
                change ((publicAdaptiveGuardedPrefixQueryProgram
                  P L default operation scalar).run source).2.1 =
                    updated.rows.map List.ofFn at hprinted
                simpa only [hquery] using hprinted
              have hh : hit = some names := by
                simpa only [hquery] using hhit
              subst printed
              subst hit
              exact publicAdaptivePhysicalStepProgram_nonterminal_singleton_return_rootExact
                P L default operation scalar base hcount
                markers rows registry updated frame cache
                lastRow hflag hnotterminal full name
                (some names) (Or.inr (by simp)) hquery
                (by simpa using hrow)

/-- Under block orthogonality, an adaptive step keeps the root exact. -/
theorem publicAdaptivePhysicalStepProgram_preserves_rootExact_at_of_paperBO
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
    (hroot : IsExactAdaptivePhysicalRootOutput
      P L base hcount state) :
    IsExactAdaptivePhysicalRootOutput P L base hcount
      ((publicAdaptivePhysicalStepProgram
        P L default operation scalar).run state) := by
  rcases state with
    ⟨source, ⟨printed,
      ⟨⟨stack, cache⟩, lastRow⟩⟩⟩
  have hsource : source =
      (base, (markers, rows)) := hstate.1
  subst source
  intro hempty
  cases stack with
  | nil =>
      rw [publicAdaptivePhysicalStepProgram_run_empty]
        at hempty ⊢
      exact hroot rfl
  | cons frame rest =>
      cases rest with
      | nil =>
          cases hflag : frame.1 with
          | true =>
              exact
                (publicAdaptivePhysicalStepProgram_entered_singleton_rootExact
                  P L default operation hmalTsev scalar
                  base hcount hpreserves markers hlen
                  rows hrows hframe printed frame cache
                  lastRow hstate hflag hempty) hempty
          | false =>
              by_cases hterminal :
                  frame.2.1.length = markers.length
              · exact
                  (publicAdaptivePhysicalStepProgram_terminal_singleton_rootExact_at_of_paperBO
                    P L hBO default operation hmalTsev
                    scalar base hcount hscalar hpreserves
                    markers hlen rows hrows hframe printed
                    frame cache lastRow hstate hflag
                    hterminal) hempty
              · exact
                  (publicAdaptivePhysicalStepProgram_nonterminal_singleton_rootExact_at_of_paperBO
                    P L hBO default operation hmalTsev
                    scalar base hcount hscalar hpreserves
                    markers hlen rows hrows hframe printed
                    frame cache lastRow hstate hflag
                    hterminal hempty) hempty
      | cons parent tail =>
          obtain ⟨calls, misses, haction⟩ :=
            publicAdaptivePhysicalStepProgram_certified_action_at_of_paperBO
              P L hBO default operation hmalTsev
              scalar base hcount hscalar hpreserves
              markers hlen rows hrows hframe
              ((base, (markers, rows)),
                (printed,
                  ((frame :: parent :: tail, cache),
                    lastRow))) hstate (by simp)
          exact False.elim
            ((haction.parent_remains frame parent tail
              cache lastRow _ calls misses) hempty)

end SymPlGH.Problem.CaiChen
