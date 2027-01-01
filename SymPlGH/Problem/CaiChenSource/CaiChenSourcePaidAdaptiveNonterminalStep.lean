module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidAdaptiveResolverProjection

/-!
# Source-paid adaptive nonterminal action

One runtime support query is resolved by the physical stack
continuation. The query reads the stored packet stack to evaluate
the current successor row; the resolver reads the projected public
base and the same mutable registry and cache.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- The program performing a source-paid adaptive nonterminal step. -/
noncomputable def sourcePaidAdaptiveNonterminalStepProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (default : Fin d)
    (capConstant capExponent : ℕ) :
    Program
      (SourcePaidAdaptiveQuerySource P L fallback operation ×
        (List (PhysicalTypeStackFrame d) × List (Fin d)))
      (AdaptivePhysicalSearchState P)
      (prodBitEncoding
        (sourcePaidAdaptiveQuerySourceEncoding P L fallback
          operation)
        (prodBitEncoding (physicalTypeStackEncoding d)
          (listBitEncoding (finBitEncoding d))))
      (adaptivePhysicalSearchStateEncoding P) := by
  let Source := sourcePaidAdaptiveQuerySourceEncoding P L fallback
    operation
  let StackLast := prodBitEncoding (physicalTypeStackEncoding d)
    (listBitEncoding (finBitEncoding d))
  let In := prodBitEncoding Source StackLast
  let source : Program _ (SourcePaidAdaptiveQuerySource P L
      fallback operation) In Source :=
    projectFirst Source StackLast
  let packet : Program _
      ((SourcePaidAdaptiveQuerySource P L fallback operation ×
          (List (PhysicalTypeStackFrame d) × List (Fin d))) ×
        SourcePaidAdaptiveQueryAnswer P)
      In (prodBitEncoding In
        (sourcePaidAdaptiveQueryAnswerEncoding P)) :=
    (Program.identity In).fanout
      ((sourcePaidSuccessorGuardedPrefixQueryProgram P L
        fallback operation default capConstant capExponent).comp
          source)
  exact (sourcePaidAdaptiveNonterminalResolveProgram P L
    fallback operation default).comp packet

/-- The nonterminal step program computes one nonterminal step. -/
@[simp] theorem sourcePaidAdaptiveNonterminalStepProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (default : Fin d)
    (capConstant capExponent : ℕ)
    (source : SourcePaidAdaptiveQuerySource P L fallback
      operation)
    (stackLast : List (PhysicalTypeStackFrame d) ×
      List (Fin d)) :
    (sourcePaidAdaptiveNonterminalStepProgram P L fallback
      operation default capConstant capExponent).run
        (source, stackLast) =
    (sourcePaidAdaptiveNonterminalResolveProgram P L fallback
      operation default).run
        ((source, stackLast),
          (sourcePaidSuccessorGuardedPrefixQueryProgram P L
            fallback operation default capConstant capExponent).run
              source) := by
  rfl

end SymPlGH.Problem.CaiChen
