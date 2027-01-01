module

public import SymPlGH.Problem.CaiChenGuarded.CaiChenGuardedScalarPhysicalSourceBridge

/-!
# Proof-only pending-parent path for a scalar call

Each physical return frame remembers a selected packet. The path
records the parent query that selected it, which is absent from the
encoded frame itself.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- A guarded scalar query: a depth, a prefix and a colour. -/
abbrev GuardedScalarQuery (d : ℕ) :=
  ℕ × (List (Fin d) × Fin d)

/-- A pending physical frame is tied to the exact parent query and
the packet printed at that parent's predecessor index. The head of
the list is the most recent parent. -/
inductive GuardedScalarPendingPath
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (stack : OriginalMarginalPacketStack P L) :
    GuardedScalarQuery d →
      List (StackScalarReturnFrame P) →
      GuardedScalarQuery d → Prop where
  | nil (root : GuardedScalarQuery d) :
      GuardedScalarPendingPath P L fallback operation stack
        root [] root
  | cons {root : GuardedScalarQuery d}
      {frames : List (StackScalarReturnFrame P)}
      (previous : ℕ) (pre : List (Fin d))
      (colour pivot : Fin d) (vector : List P.K)
      (prior : GuardedScalarPendingPath P L fallback
        operation stack root frames
          (previous + 1, (pre, colour)))
      (selected :
        (stackIndexedNormalizedPacketProgram P L fallback
          operation).run
            (stack, (previous, pre ++ [colour])) =
              some (pivot, vector)) :
      GuardedScalarPendingPath P L fallback operation stack
        root (((pivot, vector), vector.sum) :: frames)
          (previous, (pre ++ [colour], pivot))

/-- Every logical child query on a pending path has the same
original-variable arity count as its root. -/
theorem guardedScalarPendingPath_count
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (stack : OriginalMarginalPacketStack P L)
    (root current : GuardedScalarQuery d)
    (frames : List (StackScalarReturnFrame P))
    (inputVariableCount : ℕ)
    (hroot : (root.2.1.length + 1) + root.1 =
      inputVariableCount)
    (hpath : GuardedScalarPendingPath P L fallback
      operation stack root frames current) :
    (current.2.1.length + 1) + current.1 =
      inputVariableCount := by
  induction hpath with
  | nil => exact hroot
  | cons previous pre colour pivot vector prior selected ih =>
      have hparent : (pre.length + 1) + (previous + 1) =
          inputVariableCount := by simpa using ih
      simpa only [List.length_append, List.length_singleton]
        using (show (pre.length + 1 + 1) + previous =
          inputVariableCount by omega)

/-- The logical suffix level decreases along selected-packet
descent, so every pending parent stays below the root level. -/
theorem guardedScalarPendingPath_level_le_root
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (stack : OriginalMarginalPacketStack P L)
    (root current : GuardedScalarQuery d)
    (frames : List (StackScalarReturnFrame P))
    (hpath : GuardedScalarPendingPath P L fallback
      operation stack root frames current) :
    current.1 ≤ root.1 := by
  induction hpath with
  | nil => exact le_refl _
  | cons previous pre colour pivot vector prior selected ih =>
      omega

end SymPlGH.Problem.CaiChen
