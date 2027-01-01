module

public import SymPlGH.Problem.Native.NativeGradedRightCarryPassage
public import SymPlGH.Problem.Native.NativeMarkedSourcePacket

/-!
# The occupied original cut of a higher carry

The native marked fusion return projects onto the fine class chart
used by the two source passages. The original charge stays on its
one-site cut and the chart length is the fine class width's square root.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeCarryChart

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I J C : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]
  {side : Bool} {colour : I ↪ Fin l ⊕ Fin r} {d : R.PortCurrent}
  (T : NativeCarryChart side R colour embed d J C)
  (control : CheckerboardEncoderControl R side colour embed)
  (complete : ∀ x : Fin l ⊕ Fin r, shoreSide x = side → x ∈ Set.range colour)

local notation "H" => physicalPinChart (singleHostNumbering colour)

/-- Use the original actual fusion return and its own field
payment as the occupied projector of the charged packet. -/
def carryPacketCut : NativePacketCut R embed (fun _ : Fin 1 => side) (fun _ => d) J where
  chart := H * T.carryChart
  isometry := NativeCarryChart.physicalChart_isometry (colour := colour) _ T.carryChart_isometry
  gauge := Units.mk0 (balancedCopyScale T.fineWidth) (balancedCopyScale_ne_zero _ T.finePositive)
  projector := T.placedCarryIdentity control.mirror
  projectorScale := Units.mk0 (T.carryIdentityScale control.conjugate)
    (T.carryIdentityScale_ne_zero control.conjugate)
  projectorRead := T.placedCarryIdentity_table control.mirror control.conjugate control.compatible
    control.edge control.left control.right complete

/-- The chart of the carry packet cut is the Hadamard matrix times the carry chart. -/
@[simp] theorem carryPacketCut_chart :
    (T.carryPacketCut control complete).chart = H * T.carryChart := rfl

/-- The gauge of the carry packet cut is the balanced copy scale of the fine width. -/
@[simp] theorem carryPacketCut_gauge :
    (↑(T.carryPacketCut control complete).gauge : ℂ) = balancedCopyScale T.fineWidth := rfl

end SymPlGH.TwoSorted.NativeCarryChart
