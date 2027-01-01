module

public import SymPlGH.Problem.Marked.MarkedDisjointUnion
public import SymPlGH.Problem.Marked.MarkedBoundaryRotate

/-!
# Place two independent marked return collars

Two single-rail returns can be placed consecutively with the
second return's cut turned over its two ports. The outer cut reads
the two incoming rails in reverse and the two outgoing rails
in forward order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedTwoSidedReturn

open scoped Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

private def pairBoundary {C : Type} (u v : Fin 2 → C) : Fin 4 → C :=
  Fin.append u (v ∘ (finAddFlip : Fin (1+1) ≃ Fin (1+1)).symm) ∘
    (finAddFlip : Fin (3+1) ≃ Fin (1+3)).symm

variable {u v : Fin 1 → Bool} {d e : Fin 1 → R.PortCurrent}
  (G : MarkedTwoSidedReturn R u d) (H : MarkedTwoSidedReturn R v e)

end SymPlGH.TwoSorted.MarkedTwoSidedReturn
