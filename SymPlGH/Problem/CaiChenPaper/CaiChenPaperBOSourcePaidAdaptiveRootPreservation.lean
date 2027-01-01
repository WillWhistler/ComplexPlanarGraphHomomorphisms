module

public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOSourcePaidAdaptiveRootTerminal
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOSourcePaidAdaptivePhysicalCertified
public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidAdaptivePhysicalAction
public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalCertifiedRootOutput

/-!
# Preservation of the exact source-paid physical root under paper BO

Only a singleton root frame can finish the physical stack. Its
entered branch uses the physical-only weighted union; its unentered
branches return exact source-paid query rows. A deeper stack keeps
its parent after every literal action.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured


/-- Under block orthogonality, an adaptive step keeps the root exact. -/
theorem sourcePaidAdaptivePhysicalStepProgram_preserves_rootExact_of_paperBO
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
    (hrows : ∀ row ∈ rows, row.length =
      sourcePaidSuccessorPrefixArity P L fallback operation source)
    (hframe : MalTsevFrame
      (SourcePaidSuccessorRowSupported P L fallback operation
        source) (fun tuple => List.ofFn tuple ∈ rows))
    (state : SourcePaidAdaptivePhysicalFullState P L fallback
      operation)
    (hstate : IsCertifiedSourcePaidAdaptiveFoldState P L fallback
      operation source hcount markers rows default state)
    (hroot : IsExactSourcePaidAdaptiveRootOutput P L fallback
      operation source hcount markers rows state) :
    IsExactSourcePaidAdaptiveRootOutput P L fallback operation
      source hcount markers rows
      ((sourcePaidAdaptivePhysicalStepProgram P L fallback
        operation default capConstant capExponent).run state) := by
  rcases state with
    ⟨static, ⟨printed,
      ⟨⟨stack, cache⟩, lastRow⟩⟩⟩
  have hstatic : static =
      (source, (markers, rows)) := hstate.1
  subst static
  intro hempty
  cases stack with
  | nil =>
      rw [sourcePaidAdaptivePhysicalStepProgram_run]
        at hempty ⊢
      simp only [List.head?_nil, Option.isSome_none,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        publicAdaptivePhysicalEnteredStepProgram_run,
        physicalTypeEnteredStepProgram_run_empty]
      exact hroot rfl
  | cons frame rest =>
      cases rest with
      | nil =>
          cases hflag : frame.1 with
          | true =>
              have hOld : IsCertifiedAdaptivePhysicalFoldState
                  P L (source.val.1, source.val.2.length)
                    hcount markers rows default operation
                  (((source.val.1, source.val.2.length),
                    (markers, rows)),
                    (printed, (([frame], cache), lastRow))) :=
                hstate.2
              have hemptyOld :
                  ((publicAdaptivePhysicalStepProgram
                    P L default operation scalar).run
                      (((source.val.1, source.val.2.length),
                        (markers, rows)),
                        (printed, (([frame], cache),
                          lastRow)))).2.2.1.1 = [] := by
                rw [publicAdaptivePhysicalStepProgram_run_entered
                  P L default operation scalar
                  ((source.val.1, source.val.2.length),
                    (markers, rows)) printed frame [] cache
                      lastRow hflag]
                rw [sourcePaidAdaptivePhysicalStepProgram_run]
                  at hempty
                simpa only [List.head?_cons,
                  Option.isSome_some, Option.getD_some,
                  hflag, Bool.not_true, Bool.and_false,
                  Bool.false_eq_true, ↓reduceIte] using hempty
              have hOldRoot :=
                publicAdaptivePhysicalStepProgram_entered_singleton_rootExact
                  P L default operation hmalTsev scalar
                  (source.val.1, source.val.2.length) hcount
                  hpreserves markers hlen rows hrows hframe
                  printed frame cache lastRow hOld hflag
                  hemptyOld
              have hOldResult := hOldRoot hemptyOld
              rw [publicAdaptivePhysicalStepProgram_run_entered
                P L default operation scalar
                ((source.val.1, source.val.2.length),
                  (markers, rows)) printed frame [] cache
                    lastRow hflag] at hOldResult
              rw [sourcePaidAdaptivePhysicalStepProgram_run]
              simpa only [List.head?_cons,
                Option.isSome_some, Option.getD_some,
                hflag, Bool.not_true, Bool.and_false,
                Bool.false_eq_true, ↓reduceIte,
                IsExactSourcePaidAdaptiveRootOutput] using
                  hOldResult
          | false =>
              by_cases hterminal :
                  frame.2.1.length = markers.length
              · exact
                  sourcePaidAdaptivePhysicalStepProgram_terminal_singleton_rootExact_of_paperBO
                    P L hBO fallback operation default
                    hmalTsev capConstant capExponent hexactRow
                    source hcount hpreserves markers hlen
                    rows hrows hframe printed frame cache
                    lastRow hstate hflag hterminal hempty
              · exact
                  (sourcePaidAdaptivePhysicalStepProgram_nonterminal_singleton_rootExact_of_paperBO
                    P L hBO fallback operation default
                    hmalTsev capConstant capExponent hexactRow
                    source hcount hpreserves markers hlen
                    rows hrows hframe printed frame cache
                    lastRow hstate hflag hterminal hempty)
                    hempty
      | cons parent tail =>
          have hpost :=
            sourcePaidAdaptivePhysicalStepProgram_certified_of_paperBO
              P L hBO fallback operation default hmalTsev
              scalar capConstant capExponent hexactRow source
              hcount hpreserves markers hlen rows hrows hframe
              ((source, (markers, rows)),
                (printed,
                  ((frame :: parent :: tail, cache), lastRow)))
              hstate
          obtain ⟨calls, misses, haction⟩ :=
            sourcePaidAdaptivePhysicalStepProgram_certified_action
              P L fallback operation default capConstant
              capExponent source hcount markers hlen rows
              ((source, (markers, rows)),
                (printed,
                  ((frame :: parent :: tail, cache), lastRow)))
              hstate (by simp) hpost
          exact False.elim
            ((haction.parent_remains frame parent tail
              cache lastRow _ calls misses) hempty)

end SymPlGH.Problem.CaiChen
