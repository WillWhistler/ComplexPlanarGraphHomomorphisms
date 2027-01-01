module

public import Mathlib

/-!
# Values under a complete cyclic collar turn

One step shifts the first coordinate to the last position and applies
the chosen label map to it. After exactly one circuit of the boundary,
each coordinate has been transformed once and the order is restored.
-/

@[expose] public section

namespace SymPlGH.Core

/-- Pullback on boundary assignments induced by turning the last
boundary port through a binary collar and rotating the result. -/
def cyclicTurnValues {A : Type} (n : ℕ) (flip : A → A)
    (word : Fin (n+1) → A) : Fin (n+1) → A :=
  Fin.snoc (fun i : Fin n => word i.succ) (flip (word 0))

/-- At an earlier position `i`, the cyclic turn values read the word at `i + 1`. -/
@[simp] theorem cyclicTurnValues_castSucc {A : Type}
    (n : ℕ) (flip : A → A)
    (word : Fin (n+1) → A) (i : Fin n) :
    cyclicTurnValues n flip word i.castSucc = word i.succ := by
  simp [cyclicTurnValues]

/-- At the last position, the cyclic turn values read the flipped first letter of the word. -/
@[simp] theorem cyclicTurnValues_last {A : Type}
    (n : ℕ) (flip : A → A)
    (word : Fin (n+1) → A) :
    cyclicTurnValues n flip word (Fin.last n) = flip (word 0) := by
  simp [cyclicTurnValues]

end SymPlGH.Core
