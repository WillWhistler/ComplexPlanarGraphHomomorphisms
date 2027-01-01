module

public import SymPlGH.Problem.CaiChenGuarded.CaiChenGuardedPivotCall

/-!
# Branch equations for the guarded pivot call

At a positive level an absent packet prints no child. A present
packet prints exactly one child at the preceding suffix, preserving
the encoded checked source and storing its normalized vector sum.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- If the packet at level `level` for the extended prefix is absent, the guarded pivot call at
    level `level + 1` returns `none`. -/
theorem stackScalarGuardedPivotCallProgram_succ_none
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
        (stack, (level, pre ++ [colour])) = none) :
    (stackScalarGuardedPivotCallProgram P L fallback
      operation).run
        (input, (stack, (level + 1, (pre, colour)))) =
          none := by
  rw [stackScalarGuardedPivotCallProgram_run]
  simp [hpacket]

/-- At a positive level with a found pivot, the guarded pivot call takes the pivot branch. -/
theorem stackScalarGuardedPivotCallProgram_succ_some
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (input : CheckedRawCSP L)
    (stack : OriginalMarginalPacketStack P L)
    (level : ℕ) (pre : List (Fin d))
    (colour pivot : Fin d) (vector : List P.K)
    (hpacket : (stackIndexedNormalizedPacketProgram P L
      fallback operation).run
        (stack, (level, pre ++ [colour])) =
          some (pivot, vector)) :
    (stackScalarGuardedPivotCallProgram P L fallback
      operation).run
        (input, (stack, (level + 1, (pre, colour)))) =
      some
        ((input, (stack,
          (level, (pre ++ [colour], pivot)))),
          ((pivot, vector), vector.sum)) := by
  rw [stackScalarGuardedPivotCallProgram_run]
  simp [hpacket, stackScalarPivotCandidateProgram_run]

end SymPlGH.Problem.CaiChen
