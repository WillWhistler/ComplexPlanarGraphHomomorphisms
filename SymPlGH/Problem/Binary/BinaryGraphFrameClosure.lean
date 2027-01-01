module

public import SymPlGH.Problem.AllOnesFrameComponent
public import SymPlGH.Problem.Actual.ActualBinaryLabelInsertion

/-!
# Graph values over the polynomial closure of a binary palette

Fixing the other labels makes a pinned graph value polynomial
in one label. Close each of the finitely many edge slots in
turn.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph SymPlGH SymPlGH.TwoSorted
open scoped Classical Matrix

variable {K C V E : Type} [Field K] [Fintype C] [Fintype V] [Fintype E]
  [DecidableEq V] [DecidableEq E]

private def edgeSlotPolynomial (G : MultiGraph V E) (ports : Bool → V)
    (W : E → Matrix C C K) (slot : E) (ij : C × C) : MvPolynomial (C × C) K :=
  ∑ a : V → C, if ∀ b, a (ports b) = (if b then ij.2 else ij.1) then
    ∏ e, if e = slot then MvPolynomial.X (a (G.src e),a (G.dst e))
      else MvPolynomial.C (W e (a (G.src e)) (a (G.dst e)))
  else 0

end SymPlGH
