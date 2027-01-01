module

public import SymPlGH.Problem.Selected.SelectedUnaryAnchors
public import SymPlGH.Problem.Marked.MarkedShoreSwap

/-!
# The selected unary comparison on the exchanged shore names

The same substitutions apply to the reflected reader. Double shore
exchange keeps the cut order and sends each colour and prescribed
current back to itself.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Classical Matrix

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}

namespace MarkedRectangularOperator

private def retype {u u' : Fin a → Bool} {v v' : Fin b → Bool}
    {p p' : Fin a → R.PortCurrent} {q q' : Fin b → R.PortCurrent}
    (G : MarkedRectangularOperator R u v p q)
    (hu : u = u') (hv : v = v') (hp : p = p') (hq : q = q') : MarkedRectangularOperator R u' v' p' q' := by
  subst u' v' p' q'
  exact G

private theorem flip_flip (u : Fin a → Bool) : Bool.not ∘ (Bool.not ∘ u) = u := by
  funext i
  exact Bool.not_not _

variable {u : Fin a → Bool} {v : Fin b → Bool}
  {p : Fin a → R.transpose.PortCurrent} {q : Fin b → R.transpose.PortCurrent}

end MarkedRectangularOperator

namespace PlacedUnaryPalette

variable (A : PlacedUnaryPalette R) {u : Fin a → Bool} {v : Fin b → Bool}
  {p : Fin a → R.transpose.PortCurrent} {q : Fin b → R.transpose.PortCurrent}
  (G : MarkedRectangularOperator A.residuePalette.transpose u v p q)

end PlacedUnaryPalette

namespace SelectedUnaryBank

variable (B : SelectedUnaryBank R) (roots : ProductRootResources B.seed.presentation)
  {u : Fin a → Bool} {v : Fin b → Bool}
  {p : Fin a → R.transpose.PortCurrent} {q : Fin b → R.transpose.PortCurrent}
  (G : MarkedRectangularOperator R.transpose u v p q)

end SelectedUnaryBank
end SymPlGH.TwoSorted
