module

public import SymPlGH.Problem.Marked.MarkedUniformOperators
public import SymPlGH.Problem.Marked.MarkedPortSplice

/-!
# Sewing port operators with independent control words

The two retained control intervals lie on the outside of the
seam. The resulting cut retains them both in the cyclic order
of the joined disc. Its contraction uses only the shared port.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

namespace ResidueBoundaryGadget

variable {n m : ℕ} {word : Fin m → Bool} {new : Fin n → Bool}

/-- The same physical boundary with its arity and shore word
written in a different parenthesization. -/
def retypeMarkedBoundary (G : ResidueBoundaryGadget R word) (size : n = m)
    (same : word ∘ Fin.cast size = new) : ResidueBoundaryGadget R new :=
  same ▸ G.castMarkedBoundary size

/-- Retyping the marked boundary keeps the port currents. -/
theorem retypeMarkedBoundary_current (G : ResidueBoundaryGadget R word) (size : n = m)
    (same : word ∘ Fin.cast size = new) :
    (G.retypeMarkedBoundary size same).portCurrent = G.portCurrent ∘ Fin.cast size := by
  funext i
  unfold retypeMarkedBoundary
  rw [castMarkedWord_current,castMarkedBoundary_current]
  rfl

/-- Retyping the marked boundary keeps the tensor. -/
theorem retypeMarkedBoundary_tensor (G : ResidueBoundaryGadget R word) (size : n = m)
    (same : word ∘ Fin.cast size = new) (p : Fin m → Fin l ⊕ Fin r) :
    (G.retypeMarkedBoundary size same).tensor (p ∘ Fin.cast size) = G.tensor p := by
  unfold retypeMarkedBoundary
  rw [castMarkedWord_tensor,castMarkedBoundary_tensor]
  rfl

end ResidueBoundaryGadget

namespace MarkedRectangularOperator

open SymPlGH.TwoSorted.ResidueBoundaryGadget

variable {a b c m n : ℕ} {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool}
variable {first : Fin m → Bool} {last : Fin n → Bool}

private theorem appendZero {k h : ℕ} :
    Fin.append (fun _ : Fin k => (0 : R.PortCurrent)) (fun _ : Fin h => 0) = fun _ => 0 := by
  funext i
  exact Fin.addCases (fun j => Fin.append_left _ _ j) (fun j => Fin.append_right _ _ j) i

end MarkedRectangularOperator
end SymPlGH.TwoSorted
