module

public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardBodyStepMaps
public import SymPlGH.Problem.Marked.MarkedPlacedJoinChart
public import SymPlGH.Problem.SeamPlacementTransport

/-!
# Address the actual four-wire checkerboard seam

The turned head and tail align with their four shared cut
indices. Its other vertices retain the exact private addresses
of the combined right graph.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record.CheckerboardSiteCoupon

open SymPlGH.TwoSorted MarkedRectangularOperator
open SymPlGH.Record.CheckerboardBodyWire

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
    {grade leaf : R.PortCurrent} (D : CheckerboardSiteCouponMenu R side false grade leaf)
    {n : ℕ} (C : BodyIncidenceChart D n)

local notation "d" => (3+checkerboardSiteArity n)
abbrev NativeCheckerboardBodyPlacement.H := rightTurn D n
open NativeCheckerboardBodyPlacement
abbrev keptPort := rightPorts n (RightPrivate D n)
private abbrev number := rightNumber n (RightPrivate D n)

set_option maxHeartbeats 400000 in
theorem rightPort_read (i : Fin (d+4)) :
    (rightTurnChart D C).incidence.vertex ((H D (n := n)).ports i) =
      keptPort D (n := n) i := by
  refine Fin.addCases (m := d) (n := 4) (fun j => ?_) (fun j => ?_) i
  · refine (rightTurnChart_kept D C j).trans ?_
    change orderedPortVertexEquiv (keptPort D (n := n)) (.inl (Fin.castAdd 4 j)) = _
    exact orderedPortVertexEquiv_port _ _
  · refine (rightTurnChart_shared D C j).trans ?_
    change orderedPortVertexEquiv (keptPort D (n := n)) (.inl (Fin.natAdd d j)) = _
    exact orderedPortVertexEquiv_port _ _

def placedRightPrivate :
    (H D (n := n)).PrivateVertex ≃ {x : RightVertex D n // x ∉ Set.range (keptPort D (n := n))} :=
  privatePortEquiv (H D (n := n)).ports (keptPort D (n := n)) (rightTurnChart D C).incidence.vertex
    (Equiv.refl _) (rightPort_read D C)

private theorem privatePortEquiv_value {i j : ℕ} {U V : Type} (port : Fin i ↪ U)
    (other : Fin j ↪ V) (move : U ≃ V) (order : Fin i ≃ Fin j)
    (read : ∀ k, move (port k) = other (order k)) (p : {u : U // u ∉ Set.range port}) :
    (privatePortEquiv port other move order read p).val = move p.val := rfl

private theorem placedRightPrivate_value (p : (H D (n := n)).PrivateVertex) :
    (placedRightPrivate D C p).val = (rightTurnChart D C).incidence.vertex p.val :=
  privatePortEquiv_value (H D (n := n)).ports (keptPort D (n := n))
    (rightTurnChart D C).incidence.vertex (Equiv.refl _) (rightPort_read D C) p

abbrev S_nativeCheckerboardBodyPlacement := splitAtom D n

/-- Use the physical cut of the actual split and actual turned
product as the exact four-wire placement. -/
def placedBodyStep :
    BoundarySeamPlacement 2 4 d (S_nativeCheckerboardBodyPlacement D (n := n)).PrivateVertex (H D (n := n)).PrivateVertex
      (BodyVertex D (n+1)) :=
  (((stepPlacement n (S_nativeCheckerboardBodyPlacement D (n := n)).PrivateVertex (RightPrivate D n)).rebasePrivate
    (Equiv.refl _) (placedRightPrivate D C))).mapTarget (stepVertexNames D n)

/-- The placed body step sends a split seam vertex to its split address. -/
theorem placedBodyStep_left (v : (S_nativeCheckerboardBodyPlacement D (n := n)).SeamPieceVertex (a := 2) (b := 4)) :
    (placedBodyStep D C).left v = splitAddress D n v := by
  rcases v with _ | (_ | _) <;> rfl

private theorem step_right_map (n : ℕ) (V W : Type)
    (z : Fin (3+checkerboardSiteArity n) ⊕
      (Fin 4 ⊕ {x : RightWire n ⊕ W // x ∉ Set.range (rightPorts n W)})) :
    (stepPlacement n V W).right z =
      (rightNumber n W z).map (fun w => successor n (.inr w)) Sum.inr := rfl

private theorem map_right {a b c : ℕ} {V W V' W' X Y : Type}
    (B : BoundarySeamPlacement a b c V W X) (L : V' ≃ V) (R : W' ≃ W) (E : X ≃ Y)
    (p : W') :
    ((B.rebasePrivate L R).mapTarget E).right (.inr (.inr p)) =
      E (B.right (.inr (.inr (R p)))) := rfl

set_option maxHeartbeats 600000 in
/-- The placed body step sends a right turn seam vertex to the right address of its charted vertex. -/
theorem placedBodyStep_right (v : (H D (n := n)).SeamPieceVertex (a := d) (b := 4)) :
    (placedBodyStep D C).right v = rightAddress D n
      ((rightTurnChart D C).incidence.vertex ((H D (n := n)).seamPieceNumber v)) := by
  rcases v with i | (j | p)
  · rw [(H D (n := n)).seamPieceNumber_kept (a := d) (b := 4),rightTurnChart_kept]
    rfl
  · rw [(H D (n := n)).seamPieceNumber_shared (a := d) (b := 4),rightTurnChart_shared]
    rfl
  · rw [(H D (n := n)).seamPieceNumber_private (a := d) (b := 4)]
    unfold placedBodyStep
    rw [map_right,step_right_map]
    have read : number D (n := n) (.inr (.inr (placedRightPrivate D C p))) =
        (placedRightPrivate D C p).val :=
      orderedPortVertexEquiv_private (keptPort D (n := n)) (placedRightPrivate D C p)
    rw [read,placedRightPrivate_value]
    rfl

/-- The `i`-th exterior vertex of the placed body step is the `i`-th contour vertex of the next
    work operator. -/
theorem placedBodyStep_exterior (i : Fin (2+d)) :
    (placedBodyStep D C).vertices (.inl i) =
      .inl (operatorContour (work (n := n+1) 0) (outputs (n+1)) i) := by
  unfold placedBodyStep
  rw [BoundarySeamPlacement.mapTarget_vertices,BoundarySeamPlacement.rebasePrivate_exterior,stepPlacement_exterior]
  rfl

end SymPlGH.Record.CheckerboardSiteCoupon
