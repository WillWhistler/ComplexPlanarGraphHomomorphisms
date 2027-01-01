module

public import SymPlGH.Problem.Marked.MarkedRectangularOperator
public import SymPlGH.Problem.Marked.MarkedPortSplice

/-!
# Reflect both ordered cuts of a marked rectangular operator

Keep the original marked graph and reverse the order within each
cut. The field coefficients and the current of each port are the
ones at the corresponding original vertex.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH.TwoSorted.ResidueBoundaryGadget

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {u : Fin a → Bool} {v : Fin b → Bool}
  {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
  (G : MarkedRectangularOperator R u v p q)

local notation "Colour" => Fin l ⊕ Fin r

theorem reflect_contour {S : Type} (u : Fin a → S) (v : Fin b → S) :
    operatorContour (u ∘ Fin.rev) (v ∘ Fin.rev) = Fin.append u (v ∘ Fin.rev) := by
  unfold operatorContour
  congr 1
  funext i
  simp only [Function.comp_apply,Fin.rev_rev]

def reflectGadget : ResidueBoundaryGadget R (operatorContour (u ∘ Fin.rev) (v ∘ Fin.rev)) :=
  (reflect_contour u v).symm ▸ G.gadget.turnOperatorCut.rotateMarkedBlocks

theorem reflectGadget_current :
    G.reflectGadget.portCurrent =
      Fin.append (G.gadget.turnOperatorCut.portCurrent ∘ Fin.natAdd b)
        (G.gadget.turnOperatorCut.portCurrent ∘ Fin.castAdd a) := by
  funext i
  unfold reflectGadget
  rw [castMarkedWord_current]
  exact congrFun (rotateMarkedBlocks_portCurrent (u := v ∘ Fin.rev) (v := u) G.gadget.turnOperatorCut) i

/-- Reflect the whole placed rectangle, keeping the names of the
original vertices and the literal marks. -/
def reflect : MarkedRectangularOperator R (u ∘ Fin.rev) (v ∘ Fin.rev) (p ∘ Fin.rev) (q ∘ Fin.rev) where
  gadget := G.reflectGadget
  entry i := by
    rw [G.reflectGadget_current,Fin.append_left]
    change R.CurrentNeutral (u i.rev) (G.gadget.turnOperatorCut.portCurrent (Fin.natAdd b i.rev) + p i.rev)
    rw [G.gadget.turnOperatorCut_exitCurrent]
    exact G.entry i.rev
  exit i := by
    rw [G.reflectGadget_current,Fin.append_right]
    change R.CurrentNeutral (v i.rev) (G.gadget.turnOperatorCut.portCurrent (Fin.castAdd a i) - q i.rev)
    have position : G.gadget.turnOperatorCut.portCurrent (Fin.castAdd a i) =
        G.gadget.portCurrent (Fin.natAdd a i.rev) := by
      simpa only [Fin.rev_rev] using G.gadget.turnOperatorCut_entryCurrent i.rev
    rw [position]
    exact G.exit i.rev

/-- The two cuts use the reversed assignments on the same placed map. -/
theorem table_reflect (y : Fin b → Colour) (x : Fin a → Colour) :
    G.reflect.table (y ∘ Fin.rev) (x ∘ Fin.rev) = G.table y x := by
  change G.reflectGadget.tensor (operatorContour (x ∘ Fin.rev) (y ∘ Fin.rev)) = G.gadget.tensor (operatorContour x y)
  unfold reflectGadget
  rw [castMarkedWord_tensor,reflect_contour]
  exact (rotateMarkedBlocks_tensor (u := v ∘ Fin.rev) (v := u) G.gadget.turnOperatorCut
    (y ∘ Fin.rev) x).trans (G.gadget.turnOperatorCut_tensor x y)

end SymPlGH.TwoSorted.MarkedRectangularOperator
