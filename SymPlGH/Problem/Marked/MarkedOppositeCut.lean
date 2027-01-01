module

public import SymPlGH.Problem.Marked.MarkedRectangularOperator

/-!
# Turn an ordered operator across its opposite cut

The same placed graph keeps its colour coefficients. The two
intervals trade their roles and both currents change sign.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {u : Fin a → Bool} {v : Fin b → Bool}
  {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}

variable (G : MarkedRectangularOperator R u v p q)

/-- The original slot numbers read at the opposite signed cut. -/
def oppositeCut : MarkedRectangularOperator R v u (-q) (-p) where
  gadget := G.gadget.turnOperatorCut
  entry i := by
    rw [ResidueBoundaryGadget.turnOperatorCut_entryCurrent]
    change R.CurrentNeutral (v i) (G.gadget.portCurrent (Fin.natAdd a i) + -q i)
    rw [← sub_eq_add_neg]
    exact G.exit i
  exit i := by
    rw [ResidueBoundaryGadget.turnOperatorCut_exitCurrent]
    change R.CurrentNeutral (u i) (G.gadget.portCurrent (Fin.castAdd b i.rev) - -p i)
    rw [sub_neg_eq_add]
    exact G.entry i

/-- The literal transpose comes from the same physical position of
each socket. -/
theorem table_oppositeCut (x : Fin a → Fin l ⊕ Fin r) (y : Fin b → Fin l ⊕ Fin r) :
    G.oppositeCut.table x y = G.table y x :=
  G.gadget.turnOperatorCut_tensor x y

end SymPlGH.TwoSorted.MarkedRectangularOperator
