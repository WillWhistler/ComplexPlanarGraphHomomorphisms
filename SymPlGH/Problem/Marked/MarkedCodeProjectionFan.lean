module

public import SymPlGH.Problem.Marked.MarkedCablePermutation
public import SymPlGH.Problem.Marked.MarkedInputCopy

/-!
# A common neutral centre for supported through-wires

Use parallel copies of the actual through-wire and identify
their whole input interval at one vertex. The external order is
the original order, and the exact table sums the centre colour once.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open Matrix
open scoped Classical BigOperators

variable {l r h a b : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
  {F : Type} [Field F]
local notation "Colour" => Fin l ⊕ Fin r

namespace UniformNeutralMarkedOperator

theorem uniform_contour_word :
    (fun _ : Fin (a+b) => side) = operatorContour (fun _ : Fin a => side) (fun _ : Fin b => side) := by
  funext i
  unfold operatorContour
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp only [Fin.append_left, Fin.append_right, Function.comp_apply]

/-- Split a neutral uniform contour at an ordered input interval,
leaving the actual graph and all of its marks fixed. -/
def ofUniformContour {a b : ℕ} (G : ResidueBoundaryGadget R (fun _ : Fin (a+b) => side))
    (neutral : G.HasNeutralPorts) : UniformNeutralMarkedOperator R side a b where
  gadget := uniform_contour_word ▸ G
  entry i := by
    rw [add_zero, ResidueBoundaryGadget.castMarkedWord_current]
    exact neutral (Fin.castAdd b i.rev)
  exit i := by
    rw [sub_zero, ResidueBoundaryGadget.castMarkedWord_current]
    exact neutral (Fin.natAdd a i)

/-- The operator obtained from a gadget with uniform contour has table at `(y, x)` equal to the
    gadget tensor at `x` reversed followed by `y`. -/
theorem table_ofUniformContour (G : ResidueBoundaryGadget R (fun _ : Fin (a+b) => side))
    (neutral : G.HasNeutralPorts) (y : Fin b → Colour) (x : Fin a → Colour) :
    (ofUniformContour G neutral).table y x = G.tensor (Fin.append (x ∘ Fin.rev) y) := by
  change (uniform_contour_word ▸ G : ResidueBoundaryGadget R
    (operatorContour (fun _ : Fin a => side) (fun _ : Fin b => side))).tensor (operatorContour x y) = _
  rw [ResidueBoundaryGadget.castMarkedWord_tensor]
  rfl

end UniformNeutralMarkedOperator

namespace MarkedCableRoute

variable {n : ℕ}

end MarkedCableRoute

end SymPlGH.TwoSorted
