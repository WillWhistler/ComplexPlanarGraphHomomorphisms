module

public import SymPlGH.Problem.Marked.MarkedRectangularAdjoint

/-!
# Exact conjugation on a marked rectangular cut

Complementing the native edges and marks conjugates the table while
retaining the order of each interval. The two current words change sign.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open scoped Matrix

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {u : Fin a → Bool} {v : Fin b → Bool} {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
  (G : MarkedRectangularOperator R u v p q) (M : MarkedMirrorPlacement R)

/-- Keep the same cut, conjugating each eligible mark and edge. -/
def conjugate : MarkedRectangularOperator R u v (-p) (-q) where
  gadget := G.gadget.conjugateMarked M
  entry j := by
    rw [ResidueBoundaryGadget.conjugateMarked_current]
    change R.CurrentNeutral (u j) (-G.gadget.portCurrent (Fin.castAdd b j.rev) + -p j)
    rw [← neg_add]
    exact R.currentNeutral_neg (u j) (G.entry j)
  exit j := by
    rw [ResidueBoundaryGadget.conjugateMarked_current]
    let x := G.gadget.portCurrent (Fin.natAdd a j)
    change R.CurrentNeutral (v j) (-x - -q j)
    rw [show -x - -q j = -(x - q j) by abel]
    exact R.currentNeutral_neg (v j) (G.exit j)

/-- The table of the conjugated operator is the conjugate table. -/
theorem table_conjugate (conj : P.field.K →+* P.field.K)
    (edge : ∀ x y, P.block x y ^ (M.period-1) = conj (P.block x y))
    (left : ∀ m x, P.leftFields.get (M.leftLabel m) x = conj (P.leftFields.get m x))
    (right : ∀ m y, P.rightFields.get (M.rightLabel m) y = conj (P.rightFields.get m y)) :
    (G.conjugate M).table = G.table.map conj := by
  ext y x
  exact G.gadget.conjugateMarked_tensor M (RingHom.id _) conj edge left right (operatorContour x y)

/-- The same label calculation reads the genuine mate over the
original coefficient field when its conjugation is present. -/
theorem table_adjoint (conj : P.field.K →+* P.field.K)
    (edge : ∀ x y, P.block x y ^ (M.period-1) = conj (P.block x y))
    (left : ∀ m x, P.leftFields.get (M.leftLabel m) x = conj (P.leftFields.get m x))
    (right : ∀ m y, P.rightFields.get (M.rightLabel m) y = conj (P.rightFields.get m y)) :
    (G.adjoint M).table = (G.table.map conj)ᵀ := by
  ext x y
  change (G.gadget.conjugateMarked M).turnOperatorCut.tensor (operatorContour y x) =
    conj (G.gadget.tensor (operatorContour x y))
  rw [ResidueBoundaryGadget.turnOperatorCut_tensor]
  exact G.gadget.conjugateMarked_tensor M (RingHom.id _) conj edge left right (operatorContour x y)

end SymPlGH.TwoSorted.MarkedRectangularOperator
