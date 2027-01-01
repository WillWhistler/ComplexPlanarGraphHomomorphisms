module

public import SymPlGH.Problem.Native.NativeHostControlSleeve
public import SymPlGH.Problem.Marked.MarkedCheckerboardEncoder
public import SymPlGH.Problem.ShoreRestrictionValue
public import SymPlGH.Problem.Native.NativeRetainedHostPaths

/-!
# The actual path between the two paid neutral control ports
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement SymPlGH.Algorithm.Pfaffian SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

local notation "Colour" => Fin l ⊕ Fin r

def NativePaidSleeveConnectivity.twoPins (input output : Colour) : Fin 2 → Colour :=
  operatorContour (fun _ : Fin 1 => input) (fun _ : Fin 1 => output)
open NativePaidSleeveConnectivity

private theorem portState_agrees {V : Type} (ports : Fin 2 ↪ V) (old new : Fin 2 → Colour) (v : V)
    (agrees : ∀ i, ports i = v → old i = new i) : portState ports old v = portState ports new v := by
  by_cases named : ∃ i, ports i = v
  · exact by simp only [portState,dite_eq_left named,agrees _ (Classical.choose_spec named)]
  · simp only [portState,dite_eq_right named]

namespace ResidueBoundaryGadget

variable {word : Fin 2 → Bool} (G : ResidueBoundaryGadget R word)

local notation "Graph" => G.input.graph.val.toGraph (Classical.choose G.input.graph.property)

/-- A disconnected pair of ports has a separated product table.
A nonzero two-by-two minor therefore witnesses a path of actual
edge occurrences joining the two printed ports. -/
theorem portsReach_of_twoPinMinor (a b : Bool → Colour)
    (atFirst : ∀ i, shoreSide (a i) = word 0) (atLast : ∀ j, shoreSide (b j) = word 1)
    (minor : G.tensor (twoPins (a false) (b false)) * G.tensor (twoPins (a true) (b true)) ≠
      G.tensor (twoPins (a false) (b true)) * G.tensor (twoPins (a true) (b false))) :
    Relation.EqvGen (EndpointStep (Graph).src (Graph).dst) (G.ports 0) (G.ports 1) := by
  by_contra separated
  let component := GraphCode.ClosedSelection.ofReachablePorts (valid := Classical.choose G.input.graph.property)
    (fun _ : Fin 1 => G.ports 0)
  have firstIn : G.ports 0 ∈ component.vertices :=
    GraphCode.ClosedSelection.port_mem_ofReachablePorts (fun _ : Fin 1 => G.ports 0) 0
  have lastOut : G.ports 1 ∉ component.vertices := by
    rintro ⟨_,back⟩
    exact separated (.symm _ _ back)
  let pins (i j : Bool) := twoPins (a i) (b j)
  let leftPin (i j : Bool) (v : Fin G.input.graph.val.leftVertices) :=
    (portState G.ports (pins i j) (.inl v)).bind leftState
  let rightPin (i j : Bool) (v : Fin G.input.graph.val.rightVertices) :=
    (portState G.ports (pins i j) (.inr v)).bind rightState
  let inside (i : Bool) := (G.input.restrictToComponents component).pinnedValue
    (fun v => leftPin i false (component.leftNumbering v).val)
    (fun v => rightPin i false (component.rightNumbering v).val)
  let outside (j : Bool) := (G.input.restrictToComponents component.complement).pinnedValue
    (fun v => leftPin false j (component.complement.leftNumbering v).val)
    (fun v => rightPin false j (component.complement.rightNumbering v).val)
  have inState (i j : Bool) (v : ShoreVertices G.input.graph.val) (hv : v ∈ component.vertices) :
      portState G.ports (pins i j) v = portState G.ports (pins i false) v := by
    apply portState_agrees
    intro k named
    fin_cases k
    · rfl
    · exact (lastOut (named.symm ▸ hv)).elim
  have outState (i j : Bool) (v : ShoreVertices G.input.graph.val) (hv : v ∉ component.vertices) :
      portState G.ports (pins i j) v = portState G.ports (pins false j) v := by
    apply portState_agrees
    intro k named
    fin_cases k
    · exact (hv (named ▸ firstIn)).elim
    · rfl
  have value (i j : Bool) : G.tensor (pins i j) = inside i * outside j := by
    have typed (k : Fin 2) : shoreSide (pins i j k) = word k := by
      fin_cases k
      · exact atFirst i
      · exact atLast j
    rw [tensor,ite_eq_left typed]
    change G.input.pinnedValue (leftPin i j) (rightPin i j) = _
    rw [G.input.pinnedValue_componentProduct component]
    congr 1
    · apply congrArg₂ (G.input.restrictToComponents component).pinnedValue
      · funext v
        exact congrArg (·.bind leftState) (inState i j _ (component.leftNumbering v).property)
      · funext v
        exact congrArg (·.bind rightState) (inState i j _ (component.rightNumbering v).property)
    · apply congrArg₂ (G.input.restrictToComponents component.complement).pinnedValue
      · funext v
        exact congrArg (·.bind leftState) (outState i j _ (component.complement.leftNumbering v).property)
      · funext v
        exact congrArg (·.bind rightState) (outState i j _ (component.complement.rightNumbering v).property)
  apply minor
  change G.tensor (pins false false) * G.tensor (pins true true) =
    G.tensor (pins false true) * G.tensor (pins true false)
  rw [value,value,value,value]
  ring

end ResidueBoundaryGadget

section PaidWire

variable {I : Type} {colour : I ↪ Fin l ⊕ Fin r} {side : Bool}
  (wire : UniformNeutralMarkedOperator R side 1 1) (scale : P.field.Kˣ)

local notation "graph" => wire.gadget.input.graph.val.toGraph (Classical.choose wire.gadget.input.graph.property)

variable [DecidableEq I]
  (reads : ∀ i j : I, wire.table (singleHostNumbering colour i) (singleHostNumbering colour j) =
    if i = j then (scale : P.field.K) else 0)

include reads in
/-- The marked wire with a nonzero paid identity on two distinct
control colours connects its original inlet to its original outlet. -/
theorem paidControlWire_portsReach (i j : I) (different : i ≠ j) :
    Relation.EqvGen (EndpointStep (graph).src (graph).dst) (wire.gadget.ports 0) (wire.gadget.ports 1) := by
  let rank : Bool → I := fun f => if f then j else i
  have typed (a : I) : shoreSide (colour a) = side := by
    by_contra wrong
    have diagonal := reads a a
    change wire.gadget.tensor (twoPins (colour a) (colour a)) = _ at diagonal
    have notTyped : ¬ ∀ k : Fin 2,
        shoreSide (twoPins (colour a) (colour a) k) = operatorContour (fun _ : Fin 1 => side)
            (fun _ : Fin 1 => side) k :=
      fun matchWord => wrong (matchWord 0)
    rw [ResidueBoundaryGadget.tensor,ite_eq_right notTyped,ite_eq_left rfl] at diagonal
    exact scale.ne_zero diagonal.symm
  have entry (a b : Bool) : wire.gadget.tensor (twoPins (colour (rank a)) (colour (rank b))) =
      if rank b = rank a then (scale : P.field.K) else 0 := reads (rank b) (rank a)
  apply wire.gadget.portsReach_of_twoPinMinor (colour ∘ rank) (colour ∘ rank) (fun a => typed (rank a))
      (fun b => typed (rank b))
  change wire.gadget.tensor (twoPins (colour (rank false)) (colour (rank false))) *
      wire.gadget.tensor (twoPins (colour (rank true)) (colour (rank true))) ≠
    wire.gadget.tensor (twoPins (colour (rank false)) (colour (rank true))) *
      wire.gadget.tensor (twoPins (colour (rank true)) (colour (rank false)))
  rw [entry,entry,entry,entry]
  simpa only [rank,Bool.false_eq_true,ite_false,ite_true,Ne.symm different,different,mul_zero]
    using mul_ne_zero scale.ne_zero scale.ne_zero

end PaidWire

namespace CheckerboardEncoderControl

variable {I : Type} [DecidableEq I] {colour : I ↪ Fin l ⊕ Fin r} {side : Bool}
  {embed : P.field.K →+* ℂ} (control : CheckerboardEncoderControl R side colour embed)

local notation "Wire" => control.wire.gadget
local notation "Sleeve" => control.wire.nativeHostControlSleeve.gadget
local notation "Graph[" f "]" => (f).input.graph.val.toGraph (Classical.choose (f).input.graph.property)

/-- A decoder's actual paid control wire joins the two numbered ports. -/
theorem wire_portsReach (i j : I) (different : i ≠ j) :
    Relation.EqvGen (EndpointStep (Graph[Wire]).src (Graph[Wire]).dst) ((Wire).ports 0) ((Wire).ports 1) :=
  paidControlWire_portsReach control.wire control.wireScale control.readWire i j different

/-- The host sleeve is the opposite cut of the same neutral control.
Its two distinct occupied labels witness a path at the exposed ports. -/
theorem controlSleeve_portsReach (i j : I) (different : i ≠ j) :
    Relation.EqvGen (EndpointStep (Graph[Sleeve]).src (Graph[Sleeve]).dst)
      ((Sleeve).ports 0) ((Sleeve).ports 1) := by
  apply paidControlWire_portsReach control.wire.nativeHostControlSleeve control.wireScale
    (colour := colour) (i := i) (j := j) (different := different)
  intro a b
  rw [nativeHostControlSleeve_table]
  simpa only [eq_comm] using control.readWire b a

end CheckerboardEncoderControl

namespace NativeSeamPlacement

open SymPlGH.TwoSorted.NativeSourceOneRoster SymPlGH.TwoSorted.MarkedRectangularOperator

variable {q : ℕ} {Q : Presentation q q} {S : ResiduePalette Q}
  {Site Wire I : Type} {Port : Site → Type} {A : NativeSeamPlacement S Port Wire}
  {site : Site} {side : Bool} {colour : I ↪ Fin q ⊕ Fin q} {embed : Q.field.K →+* ℂ}

/-- The two literal ports of the measured neutral sleeve have the
same colour wherever its local tensor contributes. -/
theorem MeasuredFactor.controlSleeveLink_readsSameColour [Fintype Site] [Fintype Wire] [DecidableEq I]
    (control : CheckerboardEncoderControl S side colour embed)
    (F : A.MeasuredFactor site control.wire.nativeHostControlSleeve.gadget) :
    (NativeSeamPlacement.HostSocketLink.tile (A := A) site (F.order 0) (F.order 1)).ReadsSameColour := by
  intro assignment live
  let pin (i : Fin 2) := A.graph.sharedColour assignment (A.seam site (F.order i))
  have typed (i : Fin 2) : shoreSide (pin i) = side :=
    (A.graph.sharedColour_shore assignment _).trans ((congrFun F.typed i).symm.trans (by fin_cases i <;> rfl))
  obtain ⟨inp,atIn⟩ := control.complete (pin 0) (typed 0)
  obtain ⟨out,atOut⟩ := control.complete (pin 1) (typed 1)
  have pins : (A.graph.sharedColour assignment ∘ A.seam site) ∘ F.order =
      operatorContour (singleHostNumbering colour inp) (singleHostNumbering colour out) := by
    funext i
    fin_cases i
    · exact atIn.symm
    · exact atOut.symm
  have entry : entranceLocalTensor A.graph assignment site =
      control.wire.nativeHostControlSleeve.table (singleHostNumbering colour out) (singleHostNumbering colour inp) := by
    calc
      _ = (A.pieces site).socketTensor (A.graph.sharedColour assignment ∘ A.seam site) :=
        entranceLocalTensor_ofOrderedPieces A.seam A.shore A.pieces assignment site
      _ = _ := (F.tensor _).trans (congrArg (control.wire.nativeHostControlSleeve.gadget.tensor) pins)
  by_contra different
  have separate : inp ≠ out := fun same => different (atIn.symm.trans ((congrArg colour same).trans atOut))
  rw [entry,nativeHostControlSleeve_table,control.readWire,ite_eq_right separate] at live
  exact live rfl

end NativeSeamPlacement

end SymPlGH.TwoSorted
