module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidAdaptiveRootStep
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOSourcePaidAdaptiveExactCacheQuery

/-!
# Exact root through the source-paid nonterminal query under paper BO

The physical support guard returns the exact empty row when there is
no extension. A cache hit returns its certified exact row. A
supported cache miss enters a child frame and cannot finish the
singleton root stack in that step.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured


/-- Under block orthogonality, a nonterminal step on a singleton keeps the root exact. -/
theorem sourcePaidAdaptivePhysicalStepProgram_nonterminal_singleton_rootExact_of_paperBO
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
    (hnotterminal : frame.2.1.length ≠ markers.length)
    (hempty :
      ((sourcePaidAdaptivePhysicalStepProgram P L fallback
        operation default capConstant capExponent).run
          ((source, (markers, rows)),
            (printed, (([frame], cache), lastRow)))).2.2.1.1 = []) :
    IsExactSourcePaidAdaptiveRootOutput P L fallback operation
      source hcount markers rows
      ((sourcePaidAdaptivePhysicalStepProgram P L fallback
        operation default capConstant capExponent).run
          ((source, (markers, rows)),
            (printed, (([frame], cache), lastRow)))) := by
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
      have hunsupported :=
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
          rcases hunsupported with ⟨hshape, hrow⟩
          simpa only [hshape] using hrow
        simpa only [hpre] using hcurrent
      exact
        sourcePaidAdaptivePhysicalStepProgram_nonterminal_singleton_return_rootExact
          P L fallback operation default capConstant
          capExponent source hcount markers rows registry
          registry frame cache lastRow hflag hnotterminal
          none 0 none (Or.inl rfl)
          (sourcePaidSuccessorGuardedPrefixQueryProgram_unsupported
            P L fallback operation default capConstant
              capExponent request hphysical)
          hrow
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
      | none =>
          have hfull :
              ((sourcePaidSuccessorGuardedPrefixQueryProgram P L
                fallback operation default capConstant
                  capExponent).run request).1.isSome = true := by
            rw [sourcePaidSuccessorGuardedPrefixQueryProgram_supported
              P L fallback operation default capConstant
                capExponent request hsome,
              sourcePaidSuccessorPrefixQueryProgram_run]
            simp only [hphysical, Option.isSome_some]
          cases hquery :
              (sourcePaidSuccessorGuardedPrefixQueryProgram P L
                fallback operation default capConstant
                  capExponent).run request with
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
                  rw [sourcePaidAdaptivePhysicalStepProgram_run]
                    at hempty
                  simp only [List.head?_cons,
                    Option.isSome_some, Option.getD_some,
                    hflag, Bool.not_false, Bool.and_true,
                    ↓reduceIte] at hempty
                  rw [sourcePaidAdaptivePhysicalUnenteredStepProgram_run_top]
                    at hempty
                  simp only [hnotterminal, decide_false] at hempty
                  rw [sourcePaidAdaptiveNonterminalStepProgram_run_branches,
                    hquery] at hempty
                  simp [physicalTypeStackEnterFromFrameProgram_run]
                    at hempty
      | some names =>
          obtain ⟨updated, hprintedUpdated, _, hrowExact, _⟩ :=
            sourcePaidSuccessorGuardedPrefixQueryProgram_exact_cache_hit_of_paperBO
              P L hBO fallback operation default hmalTsev
              capConstant capExponent hexactRow source hcount
              hpreserves markers hlen rows hrows hframe
              frame.2.1 target hsupport htargetPre cache
              registry hexact.2.1 hsome names hhit
          have hrow : IsExactAdaptiveTypeRow P
              (originalSplitMarginal P L
                (source.val.1, source.val.2.length) hcount)
              updated [] names := by
            simpa only [hpre] using hrowExact
          cases hquery :
              (sourcePaidSuccessorGuardedPrefixQueryProgram P L
                fallback operation default capConstant
                  capExponent).run request with
          | mk full answer =>
              rcases answer with ⟨printed, name, hit⟩
              have hp : printed =
                  updated.rows.map List.ofFn := by
                change
                  ((sourcePaidSuccessorGuardedPrefixQueryProgram
                    P L fallback operation default capConstant
                      capExponent).run request).2.1 =
                    updated.rows.map List.ofFn at hprintedUpdated
                simpa only [hquery] using hprintedUpdated
              have hh : hit = some names := by
                simpa only [hquery] using hhit
              subst printed
              subst hit
              exact
                sourcePaidAdaptivePhysicalStepProgram_nonterminal_singleton_return_rootExact
                  P L fallback operation default capConstant
                  capExponent source hcount markers rows
                  registry updated frame cache lastRow hflag
                  hnotterminal full name (some names)
                  (Or.inr (by simp)) hquery hrow

end SymPlGH.Problem.CaiChen
