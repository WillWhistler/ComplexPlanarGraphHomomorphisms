module

public import SymPlGH.Core.Native.NativeWordCursorDepth
public import Mathlib.Data.List.TakeDrop
public import Mathlib.Data.Nat.Size

/-!
# Locate a cut in an addressed old word

Store the length at each instruction. A concatenation chooses the
child containing the cut. A dual replaces its offset by the
complementary offset and reverses the two pieces.
-/

@[expose] public section

namespace SymPlGH.NativeOwner

namespace WordNode

variable {A I : Type*}

/-- Count letters by reading only the operands of the instruction. -/
def letterCount (count : I → ℕ) : WordNode A I → ℕ
  | .empty => 0
  | .letter _ _ => 1
  | .cat left right => count left + count right
  | .dual of => count of

/-- The letter count of a node is the length of its word. -/
theorem letterCount_eq_length (read : I → List (A × Bool)) (node : WordNode A I) :
    node.letterCount (fun i => (read i).length) = (node.read read).length := by
  cases node <;> simp [letterCount,WordNode.read,dualWord]

end WordNode

namespace WordDag

variable {A : Type*}

/-- The numeric length read at one address of the actual instruction DAG. -/
def letterCount : {n : ℕ} → WordDag A n → Fin n → ℕ
  | _, .nil, i => i.elim0
  | _, .push d node, i => Fin.lastCases (node.letterCount d.letterCount) d.letterCount i

/-- Pushing a node keeps the letter counts of existing nodes. -/
@[simp] theorem letterCount_push_existing {n : ℕ} (d : WordDag A n) (node : WordNode A (Fin n))
    (i : Fin n) : (d.push node).letterCount i.castSucc = d.letterCount i := by simp [letterCount]

/-- The letter count of a pushed node. -/
@[simp] theorem letterCount_push_last {n : ℕ} (d : WordDag A n) (node : WordNode A (Fin n)) :
    (d.push node).letterCount (Fin.last n) = node.letterCount d.letterCount := by simp [letterCount]

/-- The letter count at an address is the length of its word. -/
theorem letterCount_eq_length {n : ℕ} (d : WordDag A n) (i : Fin n) :
    d.letterCount i = (d.read i).length := by
  induction d with
  | nil => exact i.elim0
  | push old node earlier =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [letterCount_push_last,read_push_last,funext earlier,WordNode.letterCount_eq_length]
    · rw [letterCount_push_existing,read_push_castSucc,earlier]

end WordDag

namespace WordCursor

variable {A : Type*} {n : ℕ} {d : WordDag A n}

end WordCursor
end SymPlGH.NativeOwner
