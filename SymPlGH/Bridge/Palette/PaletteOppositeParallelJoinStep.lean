module

public import SymPlGH.Bridge.Palette.PaletteMixedBoundarySwapLast

/-!
# One planar parallel join between opposite-shore blocks

The last port of a negative block and the first port of a positive
block are adjacent on the physical boundary. Closing them leaves the
same two-block shore order with one fewer port on each side.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable {F : Type} [Field F] {d : ℕ}

/-- A negative block followed by a positive block. -/
def oppositeParallelWord (negative positive : ℕ) :
    Fin (negative + positive) → Bool :=
  fun i => decide (negative ≤ i.val)

theorem oppositeParallelWord_input (a b : ℕ) :
    oppositeParallelWord (a+1) (b+1) ∘
        Fin.cast (by omega : (a+b)+2 = (a+1)+(b+1)) =
      (fun i : Fin ((a+b)+2) => decide (a+1 ≤ i.val)) := by
  funext i
  rfl

theorem oppositeParallelWord_deleted (a b : ℕ) :
    PaletteFormalBoundary.deleteBoundaryWord
        (fun i : Fin ((a+b)+2) => decide (a+1 ≤ i.val))
        (middlePairFirst a b) (middlePairSecond a b)
        (middlePair_distinct a b) =
      oppositeParallelWord a b := by
  funext i
  rw [deleteBoundaryWord_middlePair]
  apply Bool.decide_congr
  by_cases hi : i.val < a
  · simp [middlePairExpanded, hi]
    omega
  · simp [middlePairExpanded, hi]
    omega

/-- One actual planar cross-block join, preserving the order of all
surviving negative and positive ports. -/
def oppositeParallelJoinStep (a b : ℕ) (ha : 0 < a)
    (palette : Palette F d)
    (diagram : PaletteFormalBoundary palette
      (oppositeParallelWord (a+1) (b+1))) :
    PaletteFormalBoundary palette (oppositeParallelWord a b) :=
  let normalized := (diagram.castPortCount
    (by omega : (a+1)+(b+1) = (a+b)+2)).relabelColour
      (oppositeParallelWord_input a b)
  (normalized.closeMiddleCanonical ha
    (by simp [middlePairFirst, middlePairSecond])).relabelColour
      (oppositeParallelWord_deleted a b)

end SymPlGH.Bridge
