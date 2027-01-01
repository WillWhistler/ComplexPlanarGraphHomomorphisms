module

public import SymPlGH.Problem.BlackFace.BlackFaceCyclicSiteScales

/-!
# Root and splitter reads from the physical residue menu

The checked local root and split tables are needed at only the
finitely many menu indices. Retagging changes their currents by
whole periods, preserving the graph and every mark. The phase and
represented work vectors agree with these repeated indices.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record.CheckerboardSiteCoupon

open SymPlGH.TwoSorted MarkedRectangularOperator
open SymPlGH.TwoSorted.UnmarkedUnary (Colour)
open scoped Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    {side : Bool} {grade leaf : R.PortCurrent} (D : CheckerboardSiteCouponMenu R side false grade leaf)

local notation "one[" x "]" => (fun _ : Fin 1 => x)

/-- Actual work-state reads on the finite root and split menu. The
split consumes the next cyclic work vector, including wraparound. -/
structure CyclicSiteWorkRead where
  phase : Colour l r side → P.field.K
  work : Colour l r side → Fin D.period → PortState P 1
  rootScale : Fin D.period → P.field.K
  splitScale : Fin D.period → P.field.K
  phasePeriod : ∀ x, phase x ^ D.period = 1
  rootLive : ∀ k, rootScale k ≠ 0
  splitLive : ∀ k, splitScale k ≠ 0
  root : ∀ k x pins, (D.root k).table pins one[x.val] =
    (rootScale k * phase x ^ (k.val+1)) * checkerboardWorkState (work x k) x.val pins
  split : ∀ k x, (D.split k).act
    (checkerboardWorkState (checkerboardCyclicScaleAt D.positive (work x) (k.val+1)) x.val) =
    splitScale k • appendState
      (checkerboardWorkState (checkerboardCyclicScaleAt D.positive (work x) 0) x.val)
      (checkerboardWorkState (work x k) x.val)

namespace CyclicSiteWorkRead

variable {D} (C : CyclicSiteWorkRead D)

/-- The physical colour vector at any remaining work count. -/
def workAt (x : Colour l r side) (n : ℕ) : PortState P 1 :=
  checkerboardCyclicScaleAt D.positive (C.work x) n

end CyclicSiteWorkRead
end SymPlGH.Record.CheckerboardSiteCoupon
