module

public import SymPlGH.Problem.NativeSeam.NativeSeamDiskAssembly
public import SymPlGH.Problem.NativeSeam.NativeSeamCutContraction

/-!
# Placed native pieces and their named exterior

Each shared rail joins two sockets by a measured connector. Its
original name survives both in the drawing and in the field sum.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open SymPlGH.TwoSorted.NativeSourceOneRoster
open PlanarHom MultiGraph Set unitInterval

/-- The ordered pieces and their actual connectors at a replay cut. -/
structure NativeSeamPlacement {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)
    {C : Type} (Port : C → Type) (Wire : Type) where
  ends : (Σ c, Port c) ≃ Wire × Bool
  shore : Wire → Bool
  pieces : ∀ c, NativeOrderedRailPiece R (Port c) (fun p => shore (ends ⟨c,p⟩).1)
  placement : (NativeSeamGraph.ofOrderedPieces (fun c p => (ends ⟨c,p⟩).1) shore pieces).ConnectorPlacement ends

namespace NativeSeamPlacement

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {C Wire : Type} {Port : C → Type} (A : NativeSeamPlacement R Port Wire)

/-- The wire at a port of a coupon. -/
def seam (c : C) (p : Port c) : Wire := (A.ends ⟨c,p⟩).1

/-- The seam at the socket owning an end of wire `w` is `w`. -/
@[simp] theorem seam_at_endpoint (w : Wire) (b : Bool) :
    let p := A.ends.symm (w,b)
    A.seam p.1 p.2 = w :=
  congrArg Prod.fst (A.ends.apply_symm_apply (w,b))

/-- The seam graph of the placement. -/
def graph : NativeSeamGraph P Port Wire :=
  NativeSeamGraph.ofOrderedPieces A.seam A.shore A.pieces

/-- The same occurrences as the field graph, with each connector
drawn as a separate edge between its two measured sockets. -/
def drawing : PlaneDrawing (A.graph.detachedGraph A.ends) :=
  A.graph.detachedDrawing A.ends A.placement

/-- A wire is drawn by its connector. -/
@[simp] theorem drawing_curve_wire (w : Wire) : A.drawing.curve (.inr w) = A.placement.connector w := rfl

/-- A piece edge is drawn by its piece drawing. -/
@[simp] theorem drawing_curve_piece (e : A.graph.Edge) :
    A.drawing.curve (.inl e) = (A.placement.piece e.1).curve e.2 := rfl

/-- The drawing places each wire end at its port. -/
theorem drawing_point_end (w : Wire) (b : Bool) :
    let port := A.ends.symm (w,b)
    A.drawing.point (.inl (w,b)) = (A.placement.piece port.1).point (A.graph.ports port.1 port.2) := by
  cases b
  · exact (A.drawing.curve_zero (.inr w)).symm.trans (A.placement.endsAt w false)
  · exact (A.drawing.curve_one (.inr w)).symm.trans (A.placement.endsAt w true)

/-- The drawing places each socket at its placed point. -/
@[simp] theorem drawing_point_socket (c : C) (p : Port c) :
    A.drawing.point (.inl (A.ends ⟨c,p⟩)) = (A.placement.piece c).point (A.graph.ports c p) := by
  let endpoint := A.ends ⟨c,p⟩
  let point (q : Σ c, Port c) := (A.placement.piece q.1).point (A.graph.ports q.1 q.2)
  exact (A.drawing_point_end endpoint.1 endpoint.2).trans
    (congrArg point (A.ends.symm_apply_apply ⟨c,p⟩))

/-- A shared colour is summed inside the selected region precisely
when both sockets of that wire belong to selected pieces. -/
def internalWires (selected : Set C) : Set Wire :=
  {w | ∀ b : Bool, (A.ends.symm (w,b)).1 ∈ selected}

/-- The wires outside the selected coupons. -/
abbrev ExteriorWire (selected : Set C) :=
  {w : Wire // w ∉ A.internalWires selected}

/-- The exterior colourings of the selected coupons. -/
abbrev ExteriorColours (selected : Set C) := A.graph.CutExterior (A.internalWires selected)

/-- The exterior wire name is retained whenever either endpoint
belongs to a retained piece. -/
theorem mem_exteriorWires (selected : Set C) (w : Wire) :
    w ∉ A.internalWires selected ↔
      (A.ends.symm (w,false)).1 ∉ selected ∨ (A.ends.symm (w,true)).1 ∉ selected := by
  classical
  simp only [internalWires,mem_ofPred_eq,Bool.forall_bool,not_and_or]

/-- The seam of a port of an unselected coupon is an exterior wire. -/
theorem seam_exterior (selected : Set C) {c : C} (outside : c ∉ selected) (p : Port c) :
    A.seam c p ∉ A.internalWires selected := by
  intro internal
  apply outside
  have here := internal (A.ends ⟨c,p⟩).2
  simpa only [seam,Prod.mk.eta,Equiv.symm_apply_apply] using here

/-- A socket of a retained piece supplies its existing exterior
wire name directly, with its incidence proof. -/
def exteriorSocket (selected : Set C) (c : {c : C // c ∉ selected}) (p : Port c.val) :
    A.ExteriorWire selected :=
  ⟨A.seam c.val p,A.seam_exterior selected c.property p⟩

variable [Fintype C] [Fintype Wire]

/-- The tensor contraction of the seam graph. -/
def tensorContraction : P.field.K := A.graph.tensorContraction

end NativeSeamPlacement
end SymPlGH.TwoSorted
