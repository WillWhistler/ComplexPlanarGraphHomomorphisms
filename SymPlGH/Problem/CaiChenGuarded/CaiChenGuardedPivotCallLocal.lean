module

public import SymPlGH.Problem.CaiChenGuarded.CaiChenGuardedPivotCallRun

/-!
# Local value equations for one guarded pivot step

The zero-row branch returns zero. On a present row, a correct child
coordinate is multiplied by the return frame's stored vector sum.
These equations use only the selected higher row's local packet
contract and the one child answer; they do not construct a recursive
scalar evaluator.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- An absent packet at a positive level needs no child scalar call
and gives the exact zero successor marginal. -/
theorem stackScalarGuardedPivotCallProgram_zeroRow_exact
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (input : CheckedRawCSP L)
    (stack : OriginalMarginalPacketStack P L)
    (level : ℕ) (pre : List (Fin d))
    (colour : Fin d)
    (hpacket : (stackIndexedNormalizedPacketProgram P L
      fallback operation).run
        (stack, (level, pre ++ [colour])) = none)
    (hzero : ∀ child : Fin d,
      suffixMarginal (rawListWeight L input) level
        (pre ++ [colour] ++ [child]) = 0) :
    (stackScalarGuardedPivotCallProgram P L fallback
      operation).run
        (input, (stack, (level + 1, (pre, colour)))) = none ∧
      suffixMarginal (rawListWeight L input)
        (level + 1) (pre ++ [colour]) = 0 := by
  constructor
  · exact stackScalarGuardedPivotCallProgram_succ_none
      P L fallback operation input stack level pre colour
        hpacket
  · rw [suffixMarginal]
    exact Finset.sum_eq_zero (fun child _ => hzero child)

/-- A present normalized packet prints the exact child request and
its return frame. If that child answer is exact, resuming the frame
recovers the successor marginal. -/
theorem stackScalarGuardedPivotCallProgram_presentRow_exact
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (input : CheckedRawCSP L)
    (stack : OriginalMarginalPacketStack P L)
    (level : ℕ) (pre : List (Fin d))
    (colour pivot : Fin d)
    (printed : List P.K)
    (hpacket : (stackIndexedNormalizedPacketProgram P L
      fallback operation).run
        (stack, (level, pre ++ [colour])) =
          some (pivot, printed))
    (vector : Fin d → P.K)
    (hprinted : printed = List.ofFn vector)
    (hrow : ∀ child : Fin d,
      suffixMarginal (rawListWeight L input) level
        (pre ++ [colour] ++ [child]) =
      suffixMarginal (rawListWeight L input) level
        (pre ++ [colour] ++ [pivot]) * vector child)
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
  constructor
  · exact stackScalarGuardedPivotCallProgram_succ_some
      P L fallback operation input stack level pre colour
        pivot printed hpacket
  · rw [stackScalarReturnFrameResumeProgram_run,
      hanswer, hprinted, List.sum_ofFn,
      suffixMarginal, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun child _ =>
      (hrow child).symm)

end SymPlGH.Problem.CaiChen
