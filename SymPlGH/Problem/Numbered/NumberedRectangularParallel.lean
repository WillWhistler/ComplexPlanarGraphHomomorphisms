module

public import SymPlGH.Problem.DirectRailSeamMachine
public import SymPlGH.Problem.Marked.MarkedRectangularParallel
public import SymPlGH.Complexity.Structured.FramedListSplitAt
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.UnaryConversion

/-!
# Execute a native rectangular parallel product in the printed incidence
-/

@[expose] public section

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted.NativeRailPiece SymPlGH.TwoSorted.NativeSeamGraph SymPlGH.TwoSorted.MarkedRectangularOperator.CheckerboardSiteCouponMenu

variable {l r : ℕ} (P : Presentation l r)

private abbrev Sockets := listBitEncoding templateSocketBits
private abbrev Coupon := localCouponBits P
private abbrev Widths := prodBitEncoding natBitEncoding natBitEncoding
private abbrev Pair := prodBitEncoding (Coupon P) (Coupon P)
private abbrev Request := directRailSeamRequestBits P

variable {P} (R : ResiduePalette P)

variable {R} {a b c d : ℕ} {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool} {z : Fin d → Bool}
    {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent} {s : Fin c → R.PortCurrent} {t : Fin d → R.PortCurrent}
    (G : MarkedRectangularOperator R u v p q) (H : MarkedRectangularOperator R w z s t)

private theorem ofFn_cast {m n : ℕ} {X : Type} (eq : m = n) (f : Fin n → X) :
    List.ofFn (f ∘ Fin.cast eq) = List.ofFn f := by
  subst m
  rfl

local notation "rotated" => H.gadget.rotateMarkedBoundary (a := c) (b := d)
local notation "finish" => (rotated).reverseOrderedMarked
local notation "start" => G.gadget
local notation "empty" => (fun j : Fin 0 => j.elim0)

local notation "wire" => directRailSeamWireNumber (a := a+b) (b := 0) (c := d+c) (start) (finish) (empty)
local notation "shore" => directRailSeamWireNumber_side (a := a+b) (b := 0) (c := d+c) (start) (finish) (empty)
local notation "sewn" => numberedDirectRailSeam (a := a+b) (b := 0) (c := d+c)
  (start) (finish) (empty) (wire) (shore) (empty)
local notation "emptyIncidence" => numberedDirectRailSeamIncidence (a := a+b) (b := 0) (c := d+c)
  (start) (finish) (empty) (wire) (shore) (empty)
local notation "old" => (G.parallel H).gadget

set_option maxHeartbeats 800000 in
private def parallelIncidence : FieldedIncidenceEquiv (old).input (sewn).input :=
  (G.parallel_input H).symm ▸ (emptyIncidence)

end SymPlGH.TwoSorted.MarkedRectangularOperator
