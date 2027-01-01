module

public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOSourcePaidAdaptiveRootNonterminal
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOSourcePaidAdaptiveTerminalHit
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOSourcePaidAdaptiveTerminalMissExact

/-!
# Exact root through the source-paid terminal query under paper BO

The terminal resolver returns the exact empty row, a certified cache
hit, or a newly inserted exact singleton. The physical root depth
identifies that row with the type at the empty prefix.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured


/-- Under block orthogonality, a terminal step on a singleton keeps the root exact. -/
theorem sourcePaidAdaptivePhysicalStepProgram_terminal_singleton_rootExact_of_paperBO
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (default : Fin d)
    (hmalTsev : IsMalTsev operation)
    (capConstant capExponent : ℕ)
    (hexactRow : ∀ (source : SourcePaidPacketStackSource P L
          fallback operation)
        (pre : List (Fin d)),
      (pre.length + 1) + source.val.2.length =
        source.val.1.val.variableCount →
      (sourcePaidSuccessorRowProgram P L fallback operation
        capConstant capExponent).run (source, pre) =
        List.ofFn (fun colour : Fin d =>
          suffixMarginal (rawListWeight L source.val.1)
            source.val.2.length (pre ++ [colour])))
    (source : SourcePaidPacketStackSource P L fallback operation)
    (hcount :
      (sourcePaidSuccessorPrefixArity P L fallback operation
        source + 1) + source.val.2.length =
          source.val.1.val.variableCount)
    (hpreserves : PreservesRelation operation
      (SourcePaidSuccessorRowSupported P L fallback operation
        source))
    (markers : List Unit)
    (hlen : markers.length =
      sourcePaidSuccessorPrefixArity P L fallback operation source)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows, row.length =
      sourcePaidSuccessorPrefixArity P L fallback operation source)
    (hframe : MalTsevFrame
      (SourcePaidSuccessorRowSupported P L fallback operation
        source) (fun tuple => List.ofFn tuple ∈ rows))
    (printed : List (List P.K))
    (frame : PhysicalTypeStackFrame d)
    (cache : List (List (List (Fin d))))
    (lastRow : List (Fin d))
    (hstate : IsCertifiedSourcePaidAdaptiveFoldState P L fallback
      operation source hcount markers rows default
        ((source, (markers, rows)),
          (printed, (([frame], cache), lastRow))))
    (hflag : frame.1 = false)
    (hterminal : frame.2.1.length = markers.length) :
    IsExactSourcePaidAdaptiveRootOutput P L fallback operation
      source hcount markers rows
      ((sourcePaidAdaptivePhysicalStepProgram P L fallback
        operation default capConstant capExponent).run
          ((source, (markers, rows)),
            (printed, (([frame], cache), lastRow)))) := by
  change
    (originalMarginalPrefixArity P L
      (source.val.1, source.val.2.length) + 1) +
        source.val.2.length = source.val.1.val.variableCount
      at hcount
  obtain ⟨_, hOld⟩ := hstate
  obtain ⟨_, registry, hexact, _, _, hdepth, _, _⟩ := hOld
  have hprinted : printed = registry.rows.map List.ofFn := hexact.1
  subst printed
  have hpre : frame.2.1 = [] := by
    have hlenPre : frame.2.1.length = 0 := by
      simp only [IsDepthExactPhysicalTypeStack,
        List.length_singleton] at hdepth
      omega
    exact List.length_eq_zero_iff.mp hlenPre
  let request : SourcePaidAdaptiveQuerySource P L fallback
      operation :=
    (((source, ((markers, rows), frame.2.1)), cache),
      registry.rows.map List.ofFn)
  cases hphysical : (prefixExtensionProgram d default
      operation).run ((markers, rows), frame.2.1) with
  | none =>
      have hresult :=
        sourcePaidAdaptiveTerminalResultProgram_exact_unsupported
          P L fallback operation default hmalTsev
          capConstant capExponent source hcount hpreserves
          markers hlen rows hrows hframe frame.2.1
          cache registry hphysical
      have hrow : IsExactAdaptiveTypeRow P
          (originalSplitMarginal P L
            (source.val.1, source.val.2.length) hcount)
          registry [] ([] : List (Fin d)) := by
        have hcurrent : IsExactAdaptiveTypeRow P
            (originalSplitMarginal P L
              (source.val.1, source.val.2.length) hcount)
            registry frame.2.1 [] := by
          rcases hresult with ⟨hshape, hrow⟩
          simpa only [hshape] using hrow
        simpa only [hpre] using hcurrent
      exact
        sourcePaidAdaptivePhysicalStepProgram_terminal_singleton_return_rootExact
          P L fallback operation default capConstant
          capExponent source hcount markers rows registry
          registry frame cache cache lastRow [] hflag
          hterminal hresult.1 hrow
  | some fullRow =>
      have hsome : (prefixExtensionProgram d default
          operation).run ((markers, rows), frame.2.1) ≠ none := by
        rw [hphysical]
        simp
      have hpreLength : frame.2.1.length ≤
          sourcePaidSuccessorPrefixArity P L fallback operation
            source :=
        (hexact.2.2.2 frame (by simp)).1
      obtain ⟨target, hsupport, htargetPre⟩ :=
        publicAdaptivePhysicalExtensionProgram_supported_target
          P L default operation hmalTsev
          (source.val.1, source.val.2.length) hpreserves
          markers hlen rows hrows hframe frame.2.1
          hpreLength cache (registry.rows.map List.ofFn) hsome
      cases hhit :
          ((sourcePaidSuccessorGuardedPrefixQueryProgram P L
            fallback operation default capConstant
              capExponent).run request).2.2.2 with
      | some names =>
          obtain ⟨updated, hshape, _, hrowExact, _⟩ :=
            sourcePaidAdaptiveTerminalResultProgram_exact_hit_of_paperBO
              P L hBO fallback operation default hmalTsev
              capConstant capExponent hexactRow source hcount
              hpreserves markers hlen rows hrows hframe
              frame.2.1 target hsupport htargetPre cache
              registry hexact.2.1 hsome names hhit
          have hrow : IsExactAdaptiveTypeRow P
              (originalSplitMarginal P L
                (source.val.1, source.val.2.length) hcount)
              updated [] names := by
            have hcurrent : IsExactAdaptiveTypeRow P
                (originalSplitMarginal P L
                  (source.val.1, source.val.2.length) hcount)
                updated frame.2.1 names := by
              simpa only [hshape] using hrowExact
            simpa only [hpre] using hcurrent
          exact
            sourcePaidAdaptivePhysicalStepProgram_terminal_singleton_return_rootExact
              P L fallback operation default capConstant
              capExponent source hcount markers rows registry
              updated frame cache cache lastRow names hflag
              hterminal hshape hrow
      | none =>
          have hpreEq : frame.2.1 = List.ofFn target := by
            have htake : (List.ofFn target).take
                frame.2.1.length = List.ofFn target := by
              have heq : frame.2.1.length =
                  (List.ofFn target).length := by
                simp [hterminal, hlen,
                  sourcePaidSuccessorPrefixArity]
              rw [heq]
              exact List.take_length
            exact htargetPre.symm.trans htake
          obtain ⟨updated, hshape, _, _, hrowExact, _⟩ :=
            sourcePaidAdaptiveTerminalResultProgram_exact_miss_complete_of_frame_paperBO
              P L hBO fallback operation default hmalTsev
              capConstant capExponent hexactRow source hcount
              hpreserves markers hlen rows hrows hframe
              target hsupport cache registry hexact.2.1
              (by rw [hpreEq] at hsome; exact hsome)
              (by
                change
                  ((sourcePaidSuccessorGuardedPrefixQueryProgram
                    P L fallback operation default capConstant
                      capExponent).run
                      (((source, ((markers, rows),
                        frame.2.1)), cache),
                        registry.rows.map List.ofFn)).2.2.2 =
                    none at hhit
                rw [hpreEq] at hhit
                exact hhit)
          let answer :=
            (sourcePaidSuccessorGuardedPrefixQueryProgram P L
              fallback operation default capConstant
                capExponent).run request
          let result :=
            (sourcePaidAdaptiveTerminalResultProgram P L fallback
              operation default).run (request, answer)
          let row := result.2.2
          have hshapeCurrent : result =
              (updated.rows.map List.ofFn,
                ((insertPhysicalTypeProgram d).run
                  ((frame.2.1.length, row), cache), row)) := by
            dsimp only [result, row, answer, request]
            rw [hpreEq]
            exact hshape
          have hrowCurrent : IsExactAdaptiveTypeRow P
              (originalSplitMarginal P L
                (source.val.1, source.val.2.length) hcount)
              updated [] row := by
            have htargetEmpty : List.ofFn target = [] :=
              hpreEq.symm.trans hpre
            let targetRequest : SourcePaidAdaptiveQuerySource P L
                fallback operation :=
              (((source, ((markers, rows), List.ofFn target)),
                cache), registry.rows.map List.ofFn)
            let targetResult :=
              (sourcePaidAdaptiveTerminalResultProgram P L
                fallback operation default).run
                (targetRequest,
                  (sourcePaidSuccessorGuardedPrefixQueryProgram
                    P L fallback operation default capConstant
                      capExponent).run targetRequest)
            have hrowTarget : IsExactAdaptiveTypeRow P
                (originalSplitMarginal P L
                  (source.val.1, source.val.2.length) hcount)
                updated (List.ofFn target) targetResult.2.2 :=
              hrowExact
            have hrowAtEmpty : IsExactAdaptiveTypeRow P
                (originalSplitMarginal P L
                  (source.val.1, source.val.2.length) hcount)
                updated [] targetResult.2.2 :=
              Eq.mp
                (congrArg (fun pre : List (Fin d) =>
                  IsExactAdaptiveTypeRow P
                    (originalSplitMarginal P L
                      (source.val.1, source.val.2.length)
                        hcount)
                    updated pre targetResult.2.2)
                  htargetEmpty) hrowTarget
            dsimp only [row, result, answer, request]
            rw [hpreEq]
            exact hrowAtEmpty
          exact
            sourcePaidAdaptivePhysicalStepProgram_terminal_singleton_return_rootExact
              P L fallback operation default capConstant
              capExponent source hcount markers rows registry
              updated frame cache
              ((insertPhysicalTypeProgram d).run
                ((frame.2.1.length, row), cache))
              lastRow row hflag hterminal hshapeCurrent
              hrowCurrent

end SymPlGH.Problem.CaiChen
