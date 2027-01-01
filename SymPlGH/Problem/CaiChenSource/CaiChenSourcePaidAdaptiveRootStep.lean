module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidAdaptivePhysicalCertified
public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidAdaptiveRootOutput
public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidAdaptiveTerminalHit
public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidAdaptiveTerminalMissExact
public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidAdaptiveNonterminalBranches

/-!
# Exact root through a source-paid physical step

An empty physical stack is the completed weighted root. The singleton
return lemmas below expose the exact returned row of each concrete
source-paid query branch.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured


/-- A source-paid physical step that returns an exact row from its
singleton root frame preserves the exact root output. -/
theorem sourcePaidAdaptivePhysicalStepProgram_rootExact_of_singleton_return
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (default : Fin d)
    (capConstant capExponent : ℕ)
    (source : SourcePaidPacketStackSource P L fallback operation)
    (hcount :
      (sourcePaidSuccessorPrefixArity P L fallback operation
        source + 1) + source.val.2.length =
          source.val.1.val.variableCount)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (printed : List (List P.K))
    (frame : PhysicalTypeStackFrame d)
    (cache : List (List (List (Fin d))))
    (lastRow : List (Fin d))
    (updated : ActualMarginalRayRegistry P
      (originalSplitMarginal P L
        (source.val.1, source.val.2.length) hcount))
    (newCache : List (List (List (Fin d))))
    (row : List (Fin d))
    (hstep :
      (sourcePaidAdaptivePhysicalStepProgram P L fallback
        operation default capConstant capExponent).run
          ((source, (markers, rows)),
            (printed, (([frame], cache), lastRow))) =
        ((source, (markers, rows)),
          (updated.rows.map List.ofFn,
            (((physicalTypeStackReturnProgram d).run
              ([], row), newCache), row))))
    (hrow : IsExactAdaptiveTypeRow P
      (originalSplitMarginal P L
        (source.val.1, source.val.2.length) hcount)
      updated [] row) :
    IsExactSourcePaidAdaptiveRootOutput P L fallback operation
      source hcount markers rows
      ((sourcePaidAdaptivePhysicalStepProgram P L fallback
        operation default capConstant capExponent).run
          ((source, (markers, rows)),
            (printed, (([frame], cache), lastRow)))) := by
  rw [hstep]
  intro _
  exact ⟨updated, rfl, hrow⟩

/-- An unentered terminal root returns the row selected by the
source-paid resolver. Exactness of that row gives the weighted root. -/
theorem sourcePaidAdaptivePhysicalStepProgram_terminal_singleton_return_rootExact
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (default : Fin d)
    (capConstant capExponent : ℕ)
    (source : SourcePaidPacketStackSource P L fallback operation)
    (hcount :
      (sourcePaidSuccessorPrefixArity P L fallback operation
        source + 1) + source.val.2.length =
          source.val.1.val.variableCount)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (old updated : ActualMarginalRayRegistry P
      (originalSplitMarginal P L
        (source.val.1, source.val.2.length) hcount))
    (frame : PhysicalTypeStackFrame d)
    (cache cache' : List (List (List (Fin d))))
    (lastRow row : List (Fin d))
    (hflag : frame.1 = false)
    (hterminal : frame.2.1.length = markers.length)
    (hresult :
      let request : SourcePaidAdaptiveQuerySource P L fallback
          operation :=
        (((source, ((markers, rows), frame.2.1)), cache),
          old.rows.map List.ofFn)
      (sourcePaidAdaptiveTerminalResultProgram P L fallback
        operation default).run
          (request,
            (sourcePaidSuccessorGuardedPrefixQueryProgram P L
              fallback operation default capConstant
              capExponent).run request) =
        (updated.rows.map List.ofFn, (cache', row)))
    (hrow : IsExactAdaptiveTypeRow P
      (originalSplitMarginal P L
        (source.val.1, source.val.2.length) hcount)
      updated [] row) :
    IsExactSourcePaidAdaptiveRootOutput P L fallback operation
      source hcount markers rows
      ((sourcePaidAdaptivePhysicalStepProgram P L fallback
        operation default capConstant capExponent).run
          ((source, (markers, rows)),
            (old.rows.map List.ofFn,
              (([frame], cache), lastRow)))) := by
  let request : SourcePaidAdaptiveQuerySource P L fallback
      operation :=
    (((source, ((markers, rows), frame.2.1)), cache),
      old.rows.map List.ofFn)
  have hterminalStep :
      (sourcePaidAdaptiveTerminalStepProgram P L fallback
        operation default capConstant capExponent).run
          (request, []) =
        (updated.rows.map List.ofFn,
          (((physicalTypeStackReturnProgram d).run
            ([], row), cache'), row)) := by
    rw [sourcePaidAdaptiveTerminalStepProgram_run]
    exact congrArg (fun result =>
      (result.1,
        (((physicalTypeStackReturnProgram d).run
          ([], result.2.2), result.2.1), result.2.2)))
      hresult
  have hstep :
      (sourcePaidAdaptivePhysicalStepProgram P L fallback
        operation default capConstant capExponent).run
          ((source, (markers, rows)),
            (old.rows.map List.ofFn,
              (([frame], cache), lastRow))) =
        ((source, (markers, rows)),
          (updated.rows.map List.ofFn,
            (((physicalTypeStackReturnProgram d).run
              ([], row), cache'), row))) := by
    rw [sourcePaidAdaptivePhysicalStepProgram_run]
    simp only [List.head?_cons, Option.isSome_some,
      Option.getD_some, hflag, Bool.not_false,
      Bool.and_true, ↓reduceIte]
    rw [sourcePaidAdaptivePhysicalUnenteredStepProgram_run_top]
    simp only [hterminal, decide_true, ↓reduceIte]
    exact congrArg (fun mutable =>
      ((source, (markers, rows)), mutable)) hterminalStep
  exact sourcePaidAdaptivePhysicalStepProgram_rootExact_of_singleton_return
    P L fallback operation default capConstant capExponent
    source hcount markers rows (old.rows.map List.ofFn)
    frame cache lastRow updated cache' row hstep hrow

/-- A source-paid nonterminal root that returns an exact row also
preserves the completed weighted root. -/
theorem sourcePaidAdaptivePhysicalStepProgram_nonterminal_singleton_return_rootExact
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (default : Fin d)
    (capConstant capExponent : ℕ)
    (source : SourcePaidPacketStackSource P L fallback operation)
    (hcount :
      (sourcePaidSuccessorPrefixArity P L fallback operation
        source + 1) + source.val.2.length =
          source.val.1.val.variableCount)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (old updated : ActualMarginalRayRegistry P
      (originalSplitMarginal P L
        (source.val.1, source.val.2.length) hcount))
    (frame : PhysicalTypeStackFrame d)
    (cache : List (List (List (Fin d))))
    (lastRow : List (Fin d))
    (hflag : frame.1 = false)
    (hnotterminal : frame.2.1.length ≠ markers.length)
    (full : Option (List (Fin d)))
    (name : ℕ)
    (hit : Option (List (Fin d)))
    (hreturn : full = none ∨ hit.isSome = true)
    (hquery :
      (sourcePaidSuccessorGuardedPrefixQueryProgram P L fallback
        operation default capConstant capExponent).run
          (((source, ((markers, rows), frame.2.1)), cache),
            old.rows.map List.ofFn) =
        (full, (updated.rows.map List.ofFn, (name, hit))))
    (hrow : IsExactAdaptiveTypeRow P
      (originalSplitMarginal P L
        (source.val.1, source.val.2.length) hcount)
      updated [] (hit.getD [])) :
    IsExactSourcePaidAdaptiveRootOutput P L fallback operation
      source hcount markers rows
      ((sourcePaidAdaptivePhysicalStepProgram P L fallback
        operation default capConstant capExponent).run
          ((source, (markers, rows)),
            (old.rows.map List.ofFn,
              (([frame], cache), lastRow)))) := by
  let request : SourcePaidAdaptiveQuerySource P L fallback
      operation :=
    (((source, ((markers, rows), frame.2.1)), cache),
      old.rows.map List.ofFn)
  let row := hit.getD []
  have hnonterminalStep :
      (sourcePaidAdaptiveNonterminalStepProgram P L fallback
        operation default capConstant capExponent).run
          (request, ([frame], lastRow)) =
        (updated.rows.map List.ofFn,
          (((physicalTypeStackReturnProgram d).run
            ([], row), cache), row)) := by
    rw [sourcePaidAdaptiveNonterminalStepProgram_run_branches,
      hquery]
    rcases hreturn with hnone | hhit
    · subst full
      simp [row, request]
    · cases hit with
      | none => cases hhit
      | some names =>
          cases full with
          | none => simp [row, request]
          | some fullRow => simp [row, request]
  have hstep :
      (sourcePaidAdaptivePhysicalStepProgram P L fallback
        operation default capConstant capExponent).run
          ((source, (markers, rows)),
            (old.rows.map List.ofFn,
              (([frame], cache), lastRow))) =
        ((source, (markers, rows)),
          (updated.rows.map List.ofFn,
            (((physicalTypeStackReturnProgram d).run
              ([], row), cache), row))) := by
    rw [sourcePaidAdaptivePhysicalStepProgram_run]
    simp only [List.head?_cons, Option.isSome_some,
      Option.getD_some, hflag, Bool.not_false,
      Bool.and_true, ↓reduceIte]
    rw [sourcePaidAdaptivePhysicalUnenteredStepProgram_run_top]
    simp only [hnotterminal, decide_false]
    exact congrArg (fun mutable =>
      ((source, (markers, rows)), mutable)) hnonterminalStep
  exact sourcePaidAdaptivePhysicalStepProgram_rootExact_of_singleton_return
    P L fallback operation default capConstant capExponent
    source hcount markers rows (old.rows.map List.ofFn)
    frame cache lastRow updated cache row hstep hrow

end SymPlGH.Problem.CaiChen
