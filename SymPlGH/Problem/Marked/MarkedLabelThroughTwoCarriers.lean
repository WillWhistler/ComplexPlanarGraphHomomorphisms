module

public import SymPlGH.Problem.Marked.MarkedOperatorAssociator
public import SymPlGH.Problem.Native.NativeMatrixHostProduct

/-!
# Carry an ordered label word across two native carriers

The label crosses the left carrier and then the right carrier.
Each stage preserves the other carrier by its own through-wire.
The two original current words need only agree at their shared
ports, so the construction also covers an opposite-current pair.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open scoped Classical Matrix BigOperators

variable {l r a b c : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {label : Fin a → Bool} {left : Fin b → Bool} {right : Fin c → Bool}
  {g : Fin a → R.PortCurrent} {p : Fin b → R.PortCurrent} {q : Fin c → R.PortCurrent}

local notation "Colour" => Fin l ⊕ Fin r

def castInputLength {n m k : ℕ} {u : Fin n → Bool} {v : Fin k → Bool}
    {p : Fin n → R.PortCurrent} {q : Fin k → R.PortCurrent}
    (G : MarkedRectangularOperator R u v p q) (same : m = n) :
    MarkedRectangularOperator R (u ∘ Fin.cast same) v (p ∘ Fin.cast same) q := by
  subst n
  exact G

private theorem table_castInputLength {n m k : ℕ} {u : Fin n → Bool} {v : Fin k → Bool}
    {p : Fin n → R.PortCurrent} {q : Fin k → R.PortCurrent}
    (G : MarkedRectangularOperator R u v p q) (same : m = n) (y : Fin k → Colour) (x : Fin m → Colour) :
    (G.castInputLength same).table y x = G.table y (x ∘ Fin.cast same.symm) := by
  subst n
  rfl

theorem append_assoc_input {X : Type} (x : Fin a → X) (y : Fin b → X) (z : Fin c → X) :
    Fin.append (Fin.append x y) z ∘ Fin.cast (Nat.add_assoc a b c).symm = Fin.append x (Fin.append y z) := by
  rw [Fin.append_assoc]
  rfl

variable (leftWire : MarkedRectangularOperator R left left p p)
  (rightWire : MarkedRectangularOperator R right right q q)
  (first : MarkedRectangularOperator R (Fin.append label left) (Fin.append left label)
    (Fin.append g p) (Fin.append p g))
  (second : MarkedRectangularOperator R (Fin.append label right) (Fin.append right label)
    (Fin.append g q) (Fin.append q g))

/-- Pass the label through the first carrier beside the right wire. -/
def placedLabelThroughFirstCarrier :
    MarkedRectangularOperator R (Fin.append label (Fin.append left right)) (Fin.append left (Fin.append label right))
      (Fin.append g (Fin.append p q)) (Fin.append p (Fin.append g q)) :=
  ((first.parallel rightWire).associateOutputRight.castInputLength (Nat.add_assoc a b c).symm).castWordsAndCurrents
    (append_assoc_input label left right) rfl (append_assoc_input g p q) rfl

/-- The exterior label leaves after the whole two-carrier word.
The placement only joins the original ordered rectangular cuts. -/
def placedLabelThroughTwoCarriers :
    MarkedRectangularOperator R (Fin.append label (Fin.append left right)) (Fin.append (Fin.append left right) label)
      (Fin.append g (Fin.append p q)) (Fin.append (Fin.append p q) g) :=
  (placedLabelThroughFirstCarrier rightWire first).series ((leftWire.parallel second).associateOutputLeft)

/-- On the first stage the right carrier remains on its own wire. -/
theorem placedLabelThroughFirstCarrier_table (x : Fin b → Colour) (y : Fin c → Colour) (s : Fin a → Colour)
    (u : Fin b → Colour) (v : Fin c → Colour) (t : Fin a → Colour) :
    (placedLabelThroughFirstCarrier rightWire first).table (Fin.append u (Fin.append t v)) (Fin.append s (Fin.append x y)) =
      first.table (Fin.append u t) (Fin.append s x) * rightWire.table v y := by
  rw [placedLabelThroughFirstCarrier,table_castWordsAndCurrents,table_castInputLength,
    ← Fin.append_assoc,table_associateOutputRight,table_parallel]

end SymPlGH.TwoSorted.MarkedRectangularOperator
