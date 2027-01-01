module

public import SymPlGH.Problem.Marked.MarkedRectangularOperator

/-!
# Reassociate consecutive output intervals

The ports, colours, and currents stay in their numerical order.
Only the grouping of three consecutive intervals changes.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open scoped Classical

variable {l r a b c d e : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {u : Fin a → Bool} {v : Fin b → Bool} {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}

/-- Give the output cut another expression for the same length. -/
def castOutputArity (G : MarkedRectangularOperator R u v p q) (same : c = b) :
    MarkedRectangularOperator R u (v ∘ Fin.cast same) p (q ∘ Fin.cast same) := by
  subst b
  exact G

/-- Casting the output arity of an operator keeps its table. -/
theorem table_castOutputArity (G : MarkedRectangularOperator R u v p q) (same : c = b)
    (out : Fin c → Fin l ⊕ Fin r) (input : Fin a → Fin l ⊕ Fin r) :
    (G.castOutputArity same).table out input = G.table (out ∘ Fin.cast same.symm) input := by
  subst b
  rfl

/-- Transport the port types and prescribed currents by literal
pointwise equality, with the same graph and cut. -/
def castOutputWord (G : MarkedRectangularOperator R u v p q)
    {v' : Fin b → Bool} {q' : Fin b → R.PortCurrent} (types : v = v') (currents : q = q') :
    MarkedRectangularOperator R u v' p q' := by
  subst v' q'
  exact G

/-- Casting the output word of an operator keeps its table. -/
theorem table_castOutputWord (G : MarkedRectangularOperator R u v p q)
    {v' : Fin b → Bool} {q' : Fin b → R.PortCurrent} (types : v = v') (currents : q = q')
    (out : Fin b → Fin l ⊕ Fin r) (input : Fin a → Fin l ⊕ Fin r) :
    (G.castOutputWord types currents).table out input = G.table out input := by
  subst v' q'
  rfl

theorem appendAssoc_right {S : Type} (x : Fin c → S) (y : Fin d → S) (z : Fin e → S) :
    Fin.append (Fin.append x y) z ∘ Fin.cast (Nat.add_assoc c d e).symm = Fin.append x (Fin.append y z) := by
  rw [Fin.append_assoc]
  funext i
  have index : Fin.cast (Nat.add_assoc c d e) (Fin.cast (Nat.add_assoc c d e).symm i) = i := rfl
  exact congrArg (Fin.append x (Fin.append y z)) index

variable {x : Fin c → Bool} {y : Fin d → Bool} {z : Fin e → Bool}
  {s : Fin c → R.PortCurrent} {t : Fin d → R.PortCurrent} {h : Fin e → R.PortCurrent}

/-- Reassociate the same output cut, leaving its left, middle, and
right intervals in order. -/
def associateOutputRight (G : MarkedRectangularOperator R u (Fin.append (Fin.append x y) z)
    p (Fin.append (Fin.append s t) h)) :
    MarkedRectangularOperator R u (Fin.append x (Fin.append y z)) p (Fin.append s (Fin.append t h)) :=
  (G.castOutputArity (Nat.add_assoc c d e).symm).castOutputWord
    (appendAssoc_right x y z) (appendAssoc_right s t h)

/-- Reassociating the output blocks to the right keeps the table. -/
theorem table_associateOutputRight (G : MarkedRectangularOperator R u (Fin.append (Fin.append x y) z)
    p (Fin.append (Fin.append s t) h)) (out₁ : Fin c → Fin l ⊕ Fin r) (out₂ : Fin d → Fin l ⊕ Fin r)
    (out₃ : Fin e → Fin l ⊕ Fin r) (input : Fin a → Fin l ⊕ Fin r) :
    G.associateOutputRight.table (Fin.append out₁ (Fin.append out₂ out₃)) input =
      G.table (Fin.append (Fin.append out₁ out₂) out₃) input := by
  rw [associateOutputRight,table_castOutputWord,table_castOutputArity]
  exact congrArg (fun pins => G.table pins input) (Fin.append_assoc out₁ out₂ out₃).symm

/-- The opposite association on the same physical output cut. -/
def associateOutputLeft (G : MarkedRectangularOperator R u (Fin.append x (Fin.append y z))
    p (Fin.append s (Fin.append t h))) :
    MarkedRectangularOperator R u (Fin.append (Fin.append x y) z) p (Fin.append (Fin.append s t) h) :=
  (G.castOutputArity (Nat.add_assoc c d e)).castOutputWord
    (Fin.append_assoc x y z).symm (Fin.append_assoc s t h).symm

/-- Reassociating the output blocks to the left keeps the table. -/
theorem table_associateOutputLeft (G : MarkedRectangularOperator R u (Fin.append x (Fin.append y z))
    p (Fin.append s (Fin.append t h))) (out₁ : Fin c → Fin l ⊕ Fin r) (out₂ : Fin d → Fin l ⊕ Fin r)
    (out₃ : Fin e → Fin l ⊕ Fin r) (input : Fin a → Fin l ⊕ Fin r) :
    G.associateOutputLeft.table (Fin.append (Fin.append out₁ out₂) out₃) input =
      G.table (Fin.append out₁ (Fin.append out₂ out₃)) input := by
  rw [associateOutputLeft,table_castOutputWord,table_castOutputArity]
  exact congrArg (fun pins => G.table pins input) (appendAssoc_right out₁ out₂ out₃)

end SymPlGH.TwoSorted.MarkedRectangularOperator
