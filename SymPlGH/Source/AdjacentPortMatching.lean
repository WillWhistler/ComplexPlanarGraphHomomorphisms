module

public import SymPlGH.Source.Fixed.FixedPairingCurveLocal
public import Mathlib.Tactic.SplitIfs

/-!
# Adjacent pairs on an even port row

Pair consecutive ports beginning at the displayed first port.
The matching is total on an even row and has no crossing pair.
-/

@[expose] public section

namespace SymPlGH.Source

/-- The consecutive partner at an even-length ordered row. -/
def adjacentPortMate {n : ℕ} (even : n % 2 = 0) (i : Fin n) : Fin n :=
  if h : i.val % 2 = 0 then
    ⟨i.val + 1,by have bound := i.isLt; omega⟩
  else
    ⟨i.val - 1,by have bound := i.isLt; omega⟩

/-- The adjacent port mate pairs `2i` with `2i + 1`. -/
theorem adjacentPortMate_val {n : ℕ} (even : n % 2 = 0) (i : Fin n) :
    (adjacentPortMate even i).val = if i.val % 2 = 0 then i.val + 1 else i.val - 1 := by
  unfold adjacentPortMate
  split <;> rfl

/-- The adjacent port matching is an involution. -/
theorem adjacentPortMate_involutive {n : ℕ} (even : n % 2 = 0) :
    Function.Involutive (adjacentPortMate even) := by
  intro i
  apply Fin.ext
  simp only [adjacentPortMate_val]
  split_ifs <;> omega

/-- The adjacent port matching has no fixed points. -/
theorem adjacentPortMate_free {n : ℕ} (even : n % 2 = 0) (i : Fin n) :
    adjacentPortMate even i ≠ i := by
  intro same
  have value := congrArg Fin.val same
  rw [adjacentPortMate_val] at value
  split_ifs at value <;> omega

namespace FixedPortPairing

variable (code : SymPlGH.Diagram.ShapeCode)

/-- Start with consecutive chords in each even row. -/
def adjacent (even : ∀ v, code.arity v % 2 = 0) : FixedPortPairing code where
  mate v := adjacentPortMate (even v)
  mate_involutive v := adjacentPortMate_involutive (even v)
  mate_fixedPointFree v := adjacentPortMate_free (even v)

end FixedPortPairing
end SymPlGH.Source
