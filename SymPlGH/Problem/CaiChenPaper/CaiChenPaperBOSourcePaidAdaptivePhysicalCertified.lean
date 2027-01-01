module

public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOSourcePaidAdaptiveTerminalCertified
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOSourcePaidAdaptiveNonterminalCertified
public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidAdaptivePhysicalCertifiedPhysical

/-!
# Certified source-paid adaptive physical controller under paper BO

Every concrete one-step outcome preserves the same exact registry,
cache, and weighted stack invariant at the split selected by the
stored packet stack. The scalar parameter only discharges the
physical-only entered branch's interface; the source-paid query
uses its own exact row program.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Every concrete source-paid adaptive step preserves the certified
fold state under the exact successor-row and lower-frame resources. -/
theorem sourcePaidAdaptivePhysicalStepProgram_certified_of_paperBO
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (default : Fin d)
    (hmalTsev : IsMalTsev operation)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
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
    (hrows : ∀ row ∈ rows,
      row.length = sourcePaidSuccessorPrefixArity P L fallback
        operation source)
    (hframe : MalTsevFrame
      (SourcePaidSuccessorRowSupported P L fallback operation
        source)
      (fun tuple => List.ofFn tuple ∈ rows))
    (state : SourcePaidAdaptivePhysicalFullState P L fallback
      operation)
    (hstate : IsCertifiedSourcePaidAdaptiveFoldState P L fallback
      operation source hcount markers rows default state) :
    IsCertifiedSourcePaidAdaptiveFoldState P L fallback
      operation source hcount markers rows default
        ((sourcePaidAdaptivePhysicalStepProgram P L fallback
          operation default capConstant capExponent).run state) := by
  rcases state with
    ⟨static, ⟨printed,
      ⟨⟨stack, cache⟩, lastRow⟩⟩⟩
  obtain ⟨hstatic, hOld⟩ := hstate
  change static = (source, (markers, rows)) at hstatic
  subst static
  cases stack with
  | nil =>
      exact sourcePaidAdaptivePhysicalStepProgram_certified_empty
        P L fallback operation default capConstant capExponent
        source hcount markers rows printed cache lastRow
        ⟨rfl, hOld⟩
  | cons frame rest =>
      cases hflag : frame.1 with
      | true =>
          exact sourcePaidAdaptivePhysicalStepProgram_certified_entered
            P L fallback operation default hmalTsev scalar
            capConstant capExponent source hcount hpreserves
            markers hlen rows hrows hframe printed frame rest
            cache lastRow ⟨rfl, hOld⟩ hflag
      | false =>
          rw [sourcePaidAdaptivePhysicalStepProgram_run]
          simp only [List.head?_cons, Option.isSome_some,
            Option.getD_some, hflag, Bool.not_false,
            Bool.and_true, ↓reduceIte]
          rw [sourcePaidAdaptivePhysicalUnenteredStepProgram_run_top]
          by_cases hterminal : frame.2.1.length = markers.length
          · simp only [hterminal, decide_true, ↓reduceIte]
            exact ⟨rfl,
              sourcePaidAdaptiveTerminalStepProgram_certified_of_paperBO
                P L hBO fallback operation default hmalTsev
                capConstant capExponent hexactRow source hcount
                hpreserves markers hlen rows hrows hframe
                printed frame rest cache lastRow hOld hterminal⟩
          · simp only [hterminal, decide_false]
            exact ⟨rfl,
              sourcePaidAdaptiveNonterminalStepProgram_certified_of_paperBO
                P L hBO fallback operation default hmalTsev
                capConstant capExponent hexactRow source hcount
                hpreserves markers hlen rows hrows hframe
                printed frame rest cache lastRow hOld hterminal⟩

end SymPlGH.Problem.CaiChen
