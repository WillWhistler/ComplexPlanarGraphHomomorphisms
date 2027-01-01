module

public import SymPlGH.Problem.Native.NativeIntervalRosterFielded
public import SymPlGH.Problem.NativeSeam.NativeSeamIncidenceCongr
public import SymPlGH.Problem.Entrance.EntrancePaidTemplateGeometry
public import SymPlGH.Problem.Fielded.FieldedIncidenceComposition

/-!
# The two-piece marked seam in printed numbers

The two templates name one common vertex at each paired port.
The numbered fielded input uses the original roster writer and
retains the old ordered boundary, marks, and port currents.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted.NativeSeamGraph

open PlanarHom.MultiGraph SymPlGH.TwoSorted.NativeRailPiece SymPlGH.TwoSorted.NativeRailPlacement
open scoped Classical

variable {l r a b c left right : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    {u : Fin (a+b) → Bool} {v : Fin (c+b) → Bool}
    (G : ResidueBoundaryGadget R u) (H : ResidueBoundaryGadget R v)
    (matched : ∀ j : Fin b, u (Fin.natAdd a j) = v (Fin.natAdd c j))

abbrev NumberedDirectRailSeam.Port (a b c : ℕ) : Bool → Type
  | false => Fin (a+b)
  | true => Fin (c+b)
open NumberedDirectRailSeam

abbrev NumberedDirectRailSeam.Wire := Fin (a+c) ⊕ Fin b
abbrev NumberedDirectRailSeam.A := directRailSeam G H matched

def NumberedDirectRailSeam.arity (a b c : ℕ) (k : Bool) : ℕ := if k then c+b else a+b

def order_numberedDirectRailSeam (a b c : ℕ) (k : Bool) : Fin (arity a b c k) ≃ Port a b c k := by
  cases k <;> exact Equiv.refl _

def NumberedDirectRailSeam.pieces (k : Bool) : NativeOrderedRailPiece R (Port a b c k)
    ((A G H matched).side ∘ (A G H matched).seam k) where
  width := arity a b c k
  order := order_numberedDirectRailSeam a b c k
  gadget := {
    input := (A G H matched).input k
    ports := (order_numberedDirectRailSeam a b c k).toEmbedding.trans ((A G H matched).ports k)
    typed i := (A G H matched).type_agrees k ((order_numberedDirectRailSeam a b c k) i)
    ordered := by
      cases k
      · exact G.ordered
      · exact H.ordered
    legal := by
      cases k
      · exact G.legal
      · exact H.legal }

abbrev B_numberedDirectRailSeam := ofOrderedPieces (A G H matched).seam (A G H matched).side (pieces G H matched)

def NumberedDirectRailSeam.localRead (k : Bool) :
    FieldedIncidenceEquiv ((A G H matched).input k) ((B_numberedDirectRailSeam G H matched).input k) :=
  ⟨⟨Equiv.refl _,Equiv.refl _,fun _ => rfl,fun _ => rfl⟩,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

theorem NumberedDirectRailSeam.portRead (k : Bool) (i : Port a b c k) :
    (localRead G H matched k).incidence.vertex ((A G H matched).ports k i) = (B_numberedDirectRailSeam G H matched).ports k i := by
  change (A G H matched).ports k i = (A G H matched).ports k ((order_numberedDirectRailSeam a b c k) ((order_numberedDirectRailSeam a b c k).symm i))
  rw [Equiv.apply_symm_apply]

def NumberedDirectRailSeam.chart :=
  (A G H matched).incidenceCongr (B_numberedDirectRailSeam G H matched) (Equiv.refl _) (fun _ => Equiv.refl _)
    (fun k => (localRead G H matched k).incidence) (portRead G H matched) (fun _ _ => rfl)

theorem chart_vertex (k : Bool) (p : (A G H matched).Local k) :
    (chart G H matched).vertex ((A G H matched).vertex k p) =
      (B_numberedDirectRailSeam G H matched).vertex k ((localRead G H matched k).incidence.vertex p) :=
  (A G H matched).incidenceCongr_local (B_numberedDirectRailSeam G H matched) (Equiv.refl _) (fun _ => Equiv.refl _)
    (fun k => (localRead G H matched k).incidence) (portRead G H matched) (fun _ _ => rfl) k p

variable (wire : Wire (a := a) (b := b) (c := c) ≃ Fin left ⊕ Fin right)
    (shore : ∀ w, shoreSide (wire w) = (A G H matched).side w)

def NumberedDirectRailSeam.roster : NativeSeamRosterNames (A G H matched).seam (A G H matched).side (pieces G H matched) where
  count := 2
  coupon := finTwoEquiv
  shared := (left,right)
  wire := wire
  wire_shore := shore
  logical k := (pieces G H matched k).order

theorem roster_order : List.ofFn (roster G H matched wire shore).rowCoupon = [false,true] := rfl

theorem NumberedDirectRailSeam.plane : (B_numberedDirectRailSeam G H matched).graph.Planar :=
  (chart G H matched).planar_iff.mp ⟨(directRailSeamOrderedDrawing G H matched).drawing⟩

variable (law : G.MarkedSeamLaw H)

theorem chart_shore (x : (A G H matched).Vertex) :
    (B_numberedDirectRailSeam G H matched).vertexSide ((chart G H matched).vertex x) =
      shoreSide ((directRailSeamJoinNumbering G H matched law).vertex x) := by
  rw [directRailSeam_joinNumbering_shore]
  rcases x with w | ⟨k,p⟩
  · rfl
  · rw [← (A G H matched).vertex_private k p,chart_vertex,NativeSeamGraph.vertex_side,NativeSeamGraph.vertex_side]
    rfl

abbrev NumberedDirectRailSeam.layout := (roster G H matched wire shore).layoutFielded (plane G H matched)

/-- Number the original marked seam, retaining each old edge and
the literal list of marks incident at each vertex. -/
def numberedDirectRailSeamIncidence :
    FieldedIncidenceEquiv (G.joinMarkedSeam H matched law).input (fielded P (layout G H matched wire shore)) :=
  NativeSeamRosterNames.intervalRosterFieldedIncidence G H matched law (roster G H matched wire shore)
    (chart G H matched) (localRead G H matched) (chart_vertex G H matched) (chart_shore G H matched law)
    (roster_order G H matched wire shore)

/-- A join in the original palette with explicitly assigned shared
numbers and the writer's deterministic private vertex ranges. -/
def numberedDirectRailSeam : ResidueBoundaryGadget R (boundarySeamWord u v) :=
  FieldedIncidenceEquiv.boundary (G.joinMarkedSeam H matched law)
    (numberedDirectRailSeamIncidence G H matched wire shore law)

section Original

variable (X : ResidueBoundaryGadget R u) (Y : ResidueBoundaryGadget R v)
    (beforeLeft : FieldedIncidenceEquiv X.input G.input) (beforeRight : FieldedIncidenceEquiv Y.input H.input)
    (leftPorts : ∀ i, beforeLeft.incidence.vertex (X.ports i) = G.ports i)
    (rightPorts : ∀ i, beforeRight.incidence.vertex (Y.ports i) = H.ports i)

local notation "sourceSeam" => directRailSeam X Y matched

private def inputChart (k : Bool) : FieldedIncidenceEquiv ((sourceSeam).input k) ((B_numberedDirectRailSeam G H matched).input k) := by
  cases k
  · exact beforeLeft.trans (localRead G H matched false)
  · exact beforeRight.trans (localRead G H matched true)

include leftPorts rightPorts in
private theorem inputChart_port (k : Bool) (p : Port a b c k) :
    (inputChart G H matched X Y beforeLeft beforeRight k).incidence.vertex ((sourceSeam).ports k p) =
      (B_numberedDirectRailSeam G H matched).ports k p := by
  cases k
  · change ((localRead G H matched false).incidence.vertex (beforeLeft.incidence.vertex (X.ports p))) = _
    rw [leftPorts]
    exact portRead G H matched false p
  · change ((localRead G H matched true).incidence.vertex (beforeRight.incidence.vertex (Y.ports p))) = _
    rw [rightPorts]
    exact portRead G H matched true p

local notation "chartInputs" => inputChart G H matched X Y beforeLeft beforeRight
local notation "portsFrom" => inputChart_port G H matched X Y beforeLeft beforeRight leftPorts rightPorts

private def chartFrom : IncidenceEquiv (sourceSeam).graph (B_numberedDirectRailSeam G H matched).graph :=
  (sourceSeam).incidenceCongr (B_numberedDirectRailSeam G H matched) (Equiv.refl _) (fun _ => Equiv.refl _)
    (fun k => ((chartInputs) k).incidence) (portsFrom) (fun _ _ => rfl)

local notation "originChart" => chartFrom G H matched X Y beforeLeft beforeRight leftPorts rightPorts

variable (oldLaw : X.MarkedSeamLaw Y)

end Original

end SymPlGH.TwoSorted.NativeSeamGraph
