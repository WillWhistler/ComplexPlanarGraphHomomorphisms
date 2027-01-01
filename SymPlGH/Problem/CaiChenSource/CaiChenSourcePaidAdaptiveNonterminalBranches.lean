module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidAdaptiveNonterminalStep

/-!
# Source-paid nonterminal branch equation

The physical resolver reads the projected checked CSP and suffix,
but its branch conditions and mutable outputs depend only on the
actual guarded query answer and physical state.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- The source-paid nonterminal step makes one guarded successor prefix query. If the query fails,
    or succeeds with a resolved type, the top frame is popped and the type is returned to the
    stack; otherwise a new frame is entered from the current one and the last row is kept. -/
@[simp] theorem sourcePaidAdaptiveNonterminalStepProgram_run_branches
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (default : Fin d)
    (capConstant capExponent : ℕ)
    (source : SourcePaidAdaptiveQuerySource P L fallback operation)
    (stack : List (PhysicalTypeStackFrame d))
    (lastRow : List (Fin d)) :
    let answer :=
      (sourcePaidSuccessorGuardedPrefixQueryProgram P L
        fallback operation default capConstant capExponent).run
          source
    (sourcePaidAdaptiveNonterminalStepProgram P L fallback
      operation default capConstant capExponent).run
        (source, (stack, lastRow)) =
      if answer.1.isSome then
        if answer.2.2.2.isSome then
          (answer.2.1,
            (((physicalTypeStackReturnProgram d).run
                (stack.drop 1, answer.2.2.2.getD []),
              source.1.2), answer.2.2.2.getD []))
        else
          (answer.2.1,
            (((physicalTypeStackEnterFromFrameProgram d
                default operation).run
                  (source.1.1.2.1, stack),
              source.1.2), lastRow))
      else
        (answer.2.1,
          (((physicalTypeStackReturnProgram d).run
              (stack.drop 1, answer.2.2.2.getD []),
            source.1.2), answer.2.2.2.getD [])) := by
  simp [sourcePaidAdaptiveNonterminalStepProgram_run,
    sourcePaidAdaptiveNonterminalResolveProgram_run,
    sourcePaidAdaptiveQueryResolverSourceProgram_run,
    publicAdaptivePhysicalNonterminalResolveProgram]

end SymPlGH.Problem.CaiChen
