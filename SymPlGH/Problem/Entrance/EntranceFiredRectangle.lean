module

public import SymPlGH.Problem.Entrance.EntranceFixedCouponPayment
public import SymPlGH.Problem.Marked.MarkedFinalOutputSeam

/-!
# Read a fired entrance coupon at its directed cuts

The physical coupon has the ordered output followed by the reversed
input. Rotating that contour recovers its rectangular form without
altering its graph, marks, or numbered ports.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH.TwoSorted.NativeRailPiece SymPlGH.TwoSorted.ResidueBoundaryGadget

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {u : Fin a → Bool} {v : Fin b → Bool}
  {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
  {emptyCurrent : Fin 0 → R.PortCurrent}
  (G : MarkedRectangularOperator R Fin.elim0 (Fin.append v (u ∘ Fin.rev)) emptyCurrent
    (Fin.append q (fun i => -p i.rev)))

local notation "Colour" => Fin l ⊕ Fin r

theorem empty_contour {X : Type} {n : ℕ} (ports : Fin n → X) :
    operatorContour Fin.elim0 ports = ports ∘ Fin.cast (Nat.zero_add n) := by
  unfold operatorContour
  rw [show (Fin.elim0 : Fin 0 → X) ∘ Fin.rev = Fin.elim0 from Subsingleton.elim _ _,Fin.elim0_append]

def firedContour : ResidueBoundaryGadget R (Fin.append v (u ∘ Fin.rev)) :=
  G.gadget.retypeMarkedBoundary (Nat.zero_add (b+a)).symm (by
    rw [empty_contour]
    funext i
    simp only [Function.comp_apply,Fin.cast_cast,Fin.cast_eq_self])

theorem firedContour_current (i : Fin (b+a)) :
    G.firedContour.portCurrent i = G.gadget.portCurrent (Fin.natAdd 0 i) := by
  rw [firedContour,retypeMarkedBoundary_current,Function.comp_apply]
  congr 1
  apply Fin.ext
  simp only [Fin.val_cast,Fin.val_natAdd,zero_add]

private theorem firedContour_tensor (x : Fin (b+a) → Colour) :
    G.firedContour.tensor x = G.table x Fin.elim0 := by
  change _ = G.gadget.tensor (operatorContour Fin.elim0 x)
  rw [empty_contour x,firedContour,retypeMarkedBoundary,castMarkedWord_tensor,castMarkedBoundary_tensor]

/-- Read the old rectangle at the input and output from the
original coupon, after the vacuum factors have been fired. -/
def readFiredRectangle : MarkedRectangularOperator R u v p q where
  gadget := G.firedContour.rotateMarkedBlocks
  entry i := by
    change R.CurrentNeutral (u i) (G.firedContour.rotateMarkedBlocks.portCurrent (Fin.castAdd b i.rev) + p i)
    rw [rotateMarkedBlocks_portCurrent,Fin.append_left,Function.comp_apply,firedContour_current]
    have h := G.exit (Fin.natAdd b i.rev)
    rw [Fin.append_right,Function.comp_apply,Fin.rev_rev,Fin.append_right,sub_neg_eq_add] at h
    simpa only [Fin.rev_rev] using h
  exit i := by
    change R.CurrentNeutral (v i) (G.firedContour.rotateMarkedBlocks.portCurrent (Fin.natAdd a i) - q i)
    rw [rotateMarkedBlocks_portCurrent,Fin.append_right,Function.comp_apply,firedContour_current]
    have h := G.exit (Fin.castAdd a i)
    rw [Fin.append_left,Fin.append_left] at h
    exact h

/-- The fired rectangle reads the coupon table with the input reversed. -/
theorem readFiredRectangle_table (y : Fin b → Colour) (x : Fin a → Colour) :
    G.readFiredRectangle.table y x = G.table (Fin.append y (x ∘ Fin.rev)) Fin.elim0 := by
  change G.firedContour.rotateMarkedBlocks.tensor (Fin.append (x ∘ Fin.rev) y) = _
  rw [rotateMarkedBlocks_tensor,firedContour_tensor]

end SymPlGH.TwoSorted.MarkedRectangularOperator

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

open SymPlGH.TwoSorted.NativeRailPiece SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {source : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {L : NativeUniformCodeModel R false lc embed} {Q : NativeUniformCodeModel R true rc embed}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData Q}
  {Kind Slot : Type} [Fintype Kind] [Fintype Slot]
  {original : Kind → NativeOriginalSegment source} {kind : Slot → Kind}
  (roster : NativeSourceOneRoster DL DR one original kind) {n : ℕ} (coupons : Fin n → FixedCoupon original kind)

local notation "fixed[" i "]" => EntranceCompletion.firedPayment (roster.entranceCompletion coupons (Sum.inl i))
local notation "self[" i
    "]" => EntranceCompletion.firedPayment (roster.entranceCompletion coupons (Sum.inr (Subtype.mk (i, i) rfl)))

/-- The actual pre-fired fixed graph, read on its original
rectangular input and output. -/
def completedFixedCouponRectangle (i : Fin n) :
    MarkedRectangularOperator R (roster.encoding (coupons i).input).word
      (roster.encoding (coupons i).output).word (roster.encoding (coupons i).input).currents
      (roster.encoding (coupons i).output).currents :=
  fixed[i].placed.readFiredRectangle

/-- The completed fixed coupon rectangle has the completed fixed coupon table. -/
theorem completedFixedCouponRectangle_table (i : Fin n) :
    (roster.completedFixedCouponRectangle coupons i).table = roster.completedFixedCouponTable coupons i :=
  funext fun x => funext fun y => fixed[i].placed.readFiredRectangle_table x y

open SymPlGH.TwoSorted.MarkedRectangularOperator.CheckerboardSiteCouponMenu

/-- Read the numbered graph using the exact fixed coupon decoded
from that number. This changes only the indices of the cuts. -/
def completedFixedCouponRectangleAt (i : Fin n) (T : FixedCoupon original kind)
    (selected : coupons i = T) : MarkedRectangularOperator R (roster.encoding T.input).word
      (roster.encoding T.output).word (roster.encoding T.input).currents (roster.encoding T.output).currents := by
  subst T
  exact roster.completedFixedCouponRectangle coupons i

/-- The embedded table of the fixed coupon rectangle is the fixed scale times the gauge ratio of
    output to input, times the coupon value conjugated by the ambient inclusions. -/
theorem completedFixedCouponRectangleAt_map (i : Fin n) (T : FixedCoupon original kind)
    (selected : coupons i = T) :
    let A := roster.encoding T.input
    let B := roster.encoding T.output
    (roster.completedFixedCouponRectangleAt coupons i T selected).table.map embed =
      (embed (fixed[i].scale : P.field.K) * (↑(B.encoded.cut.gauge / A.encoded.cut.gauge) : ℂ)) •
        (B.ambientInclusion * T.value * A.ambientInclusionᴴ) := by
  subst T
  rw [completedFixedCouponRectangleAt,completedFixedCouponRectangle_table]
  exact roster.completedFixedCouponTable_map coupons i

/-- The physical occupied self-comparison on the original
individual directed slot. -/
def completedSelfComparisonRectangle (i : Slot) :
    MarkedRectangularOperator R (roster.encoding i).word (roster.encoding i).word
      (roster.encoding i).currents (roster.encoding i).currents :=
  self[i].placed.readFiredRectangle

/-- The completed self-comparison rectangle has the completed comparison table. -/
theorem completedSelfComparisonRectangle_table (i : Slot) :
    (roster.completedSelfComparisonRectangle coupons i).table = roster.completedComparisonTable coupons i i rfl :=
  funext fun x => funext fun y => self[i].placed.readFiredRectangle_table x y

/-- The payment of the actual pre-fired occupied comparison. -/
def completedSelfComparisonRectangleScale (i : Slot) : P.field.K :=
  (self[i].scale : P.field.K)

/-- The occupied self-comparison keeps its actual field payment
on the original projector. -/
theorem completedSelfComparisonRectangle_map (i : Slot) :
    let A := roster.encoding i
    (roster.completedSelfComparisonRectangle coupons i).table.map embed =
      embed (roster.completedSelfComparisonRectangleScale coupons i) • (A.ambientInclusion * A.ambientInclusionᴴ) := by
  intro A
  rw [completedSelfComparisonRectangle_table]
  have read := roster.completedComparisonTable_map coupons i i rfl
  change _ = (embed (self[i].scale : P.field.K) *
    (↑(A.encoded.cut.gauge / A.encoded.cut.gauge) : ℂ)) • (A.ambientInclusion * A.ambientInclusionᴴ) at read
  rw [div_self',Units.val_one,mul_one] at read
  exact read

end SymPlGH.TwoSorted.NativeSourceOneRoster
