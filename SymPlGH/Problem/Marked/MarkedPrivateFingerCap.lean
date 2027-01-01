module

public import SymPlGH.Core.Checkerboard.CheckerboardReturnCovariance
public import SymPlGH.Core.Checkerboard.CheckerboardEncoderCounit
public import SymPlGH.Problem.Marked.MarkedCheckerboardPacketEnds
public import SymPlGH.Problem.Marked.MarkedChartSupport
public import SymPlGH.Problem.Marked.MarkedOperatorAssociator

/-!
# Cap the first cut of a placed map

The counit is disjoint from the packet map. The first
output interval is empty, so the returned output word
contains exactly the ports of the packet map.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH.CopyPartition
open scoped Classical Matrix Kronecker

variable {l r a b c : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {control : Fin a → Bool} {u : Fin b → Bool} {v : Fin c → Bool}
  {h : Fin a → R.PortCurrent} {p : Fin b → R.PortCurrent} {q : Fin c → R.PortCurrent}

local notation "Colour" => Fin l ⊕ Fin r
local notation "emptyWord" => (Fin.elim0 : Fin 0 → Bool)

theorem drop_first_empty {S : Type} (y : Fin c → S) :
    Fin.append Fin.elim0 y ∘ Fin.cast (Nat.zero_add c).symm = y := by
  rw [Fin.elim0_append]
  rfl

/-- Place the control counit next to the packet operator and
trim its zero-port output from the cut. -/
def capFirst (η : MarkedRectangularOperator R control emptyWord h 0)
    (T : MarkedRectangularOperator R u v p q) :
    MarkedRectangularOperator R (Fin.append control u) v (Fin.append h p) q :=
  ((η.parallel T).castOutputArity (Nat.zero_add c).symm).castOutputWord
    (drop_first_empty v) (by
      rw [show (0 : Fin 0 → R.PortCurrent) = Fin.elim0 from Subsingleton.elim _ _]
      exact drop_first_empty q)

end SymPlGH.TwoSorted.MarkedRectangularOperator
