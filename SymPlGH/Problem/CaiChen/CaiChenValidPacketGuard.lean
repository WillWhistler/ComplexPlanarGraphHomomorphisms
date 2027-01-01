module

public import SymPlGH.Problem.CaiChen.CaiChenValidPacketAppend
public import SymPlGH.Problem.CaiChen.CaiChenStackIndexedScalarRequest
/-!
# Guarded calls from a valid completed packet stack

The physical selector at a completed suffix reads the stored class
entries. Stack validity supplies its exact zero/pivot row contract.
The child scalar answer remains an explicit input to the return
equation.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- A valid stack supplies the local packet equation at every
selected completed level. -/
theorem validOriginalMarginalPacketStack_localRows
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (input : CheckedRawCSP L)
    (stack : OriginalMarginalPacketStack P L)
    (hstack : IsValidOriginalMarginalPacketStack P L
      fallback operation input stack)
    (level : ℕ) (hlevel : level < stack.length)
    (pre : List (Fin d))
    (hlength : pre.length =
      originalMarginalPrefixArity P L (input, level)) :
    let output :=
      (stackIndexedNormalizedPacketProgram P L fallback
        operation).run (stack, (level, pre))
    (output = none →
      ∀ child : Fin d,
        suffixMarginal (rawListWeight L input) level
          (pre ++ [child]) = 0) ∧
    (∀ (pivot : Fin d) (printed : List P.K),
      output = some (pivot, printed) →
      ∃ vector : Fin d → P.K,
        printed = List.ofFn vector ∧
        ∀ child : Fin d,
          suffixMarginal (rawListWeight L input) level
            (pre ++ [child]) =
          suffixMarginal (rawListWeight L input) level
            (pre ++ [pivot]) * vector child) := by
  let record := stack[level]
  have hselected : stack[level]? = some record :=
    List.getElem?_eq_some_iff.mpr ⟨hlevel, rfl⟩
  obtain ⟨hbase, hrows⟩ :=
    validOriginalMarginalPacketStack_selected
      P L fallback operation input stack hstack level
        record hselected
  have hlen : pre.length =
      originalMarginalPrefixArity P L record.1.1.val.1 := by
    rw [hbase]
    exact hlength
  have hrow := hrows pre hlen
  have hpacket :=
    stackIndexedNormalizedPacketProgram_run_of_selected
      P L fallback operation stack level pre record
        hselected
  simpa only [hbase, hpacket] using hrow

/-- An absent guarded packet yields the exact zero successor row
when the stack contains a valid completed predecessor. -/
theorem validOriginalMarginalPacketStack_guardedZero
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (input : CheckedRawCSP L)
    (stack : OriginalMarginalPacketStack P L)
    (hstack : IsValidOriginalMarginalPacketStack P L
      fallback operation input stack)
    (level : ℕ) (hlevel : level < stack.length)
    (pre : List (Fin d)) (colour : Fin d)
    (hlength : (pre ++ [colour]).length =
      originalMarginalPrefixArity P L (input, level))
    (hpacket : (stackIndexedNormalizedPacketProgram P L
      fallback operation).run
        (stack, (level, pre ++ [colour])) = none) :
    (stackScalarGuardedPivotCallProgram P L fallback
      operation).run
        (input, (stack, (level + 1, (pre, colour)))) = none ∧
      suffixMarginal (rawListWeight L input)
        (level + 1) (pre ++ [colour]) = 0 := by
  have hrows := validOriginalMarginalPacketStack_localRows
    P L fallback operation input stack hstack level hlevel
      (pre ++ [colour]) hlength
  exact stackScalarGuardedPivotCallProgram_zeroRow_exact
    P L fallback operation input stack level pre colour
      hpacket (hrows.1 hpacket)

/-- A present guarded packet prints its exact child request. An
exact child answer then resumes to the exact successor marginal. -/
theorem validOriginalMarginalPacketStack_guardedPresent
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (input : CheckedRawCSP L)
    (stack : OriginalMarginalPacketStack P L)
    (hstack : IsValidOriginalMarginalPacketStack P L
      fallback operation input stack)
    (level : ℕ) (hlevel : level < stack.length)
    (pre : List (Fin d)) (colour pivot : Fin d)
    (printed : List P.K)
    (hlength : (pre ++ [colour]).length =
      originalMarginalPrefixArity P L (input, level))
    (hpacket : (stackIndexedNormalizedPacketProgram P L
      fallback operation).run
        (stack, (level, pre ++ [colour])) =
          some (pivot, printed))
    (answer : P.K)
    (hanswer : answer =
      suffixMarginal (rawListWeight L input) level
        (pre ++ [colour] ++ [pivot])) :
    (stackScalarGuardedPivotCallProgram P L fallback
      operation).run
        (input, (stack, (level + 1, (pre, colour)))) =
      some
        ((input, (stack,
          (level, (pre ++ [colour], pivot)))),
          ((pivot, printed), printed.sum)) ∧
      (stackScalarReturnFrameResumeProgram P).run
        (((pivot, printed), printed.sum), answer) =
      suffixMarginal (rawListWeight L input)
        (level + 1) (pre ++ [colour]) := by
  have hrows := validOriginalMarginalPacketStack_localRows
    P L fallback operation input stack hstack level hlevel
      (pre ++ [colour]) hlength
  obtain ⟨vector, hprinted, hrow⟩ :=
    hrows.2 pivot printed hpacket
  exact stackScalarGuardedPivotCallProgram_presentRow_exact
    P L fallback operation input stack level pre colour
      pivot printed hpacket vector hprinted hrow answer hanswer

end SymPlGH.Problem.CaiChen
