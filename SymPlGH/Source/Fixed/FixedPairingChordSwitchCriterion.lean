module

public import SymPlGH.Source.Fixed.FixedPairingCurveLocal

/-!
# The separating obstruction to a local chord switch

The two selected chords have endpoint order a, b, c, d.
A third chord which crosses neither of them obstructs the
switch exactly when it connects the middle interval to the
exterior interval. The statement uses the original clockwise
port coordinates.
-/

@[expose] public section

namespace SymPlGH.Source

/-- A chord separating the selected boundary intervals. -/
def PortChordSeparates {n : ℕ} (a b c d x y : Fin n) : Prop :=
  (b < x ∧ x < c ∧ (y < a ∨ d < y)) ∨
  (b < y ∧ y < c ∧ (x < a ∨ d < x))


instance {n : ℕ} (a b c d x y : Fin n) : Decidable (PortChordSeparates a b c d x y) := by
  unfold PortChordSeparates
  infer_instance

variable {n : ℕ}

end SymPlGH.Source
