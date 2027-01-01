module

public import SymPlGH.Problem.CycleRimInteriorReads

/-!
# The face-side assignment of an actual swept rim

An original nonrim dart uses its physical midpoint. An oriented rim dart
uses the common bounded-side orientation on the preceding gap. This reads
the same side along each face successor in the printed map.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.DirectedSimpleCycle

open Kasteleyn PlanarityLRRealization PlaneDrawing Set unitInterval
open SymPlGH.Bridge.RotationWheel SymPlGH.Source
open scoped Classical

variable {V E : Type} {G : MultiGraph V E} (c : DirectedSimpleCycle G)

private theorem incoming_ne_every_outgoing (i j : Fin c.length) : c.incomingPort i ≠ c.dart j := by
  intro same
  have edges := congrArg (fun d : Dart E => d.1) same
  change (c.dart (c.previous i)).1 = (c.dart j).1 at edges
  have idx := c.edge_injective edges
  subst j
  have equal : (!(c.dart (c.previous i)).2) = (c.dart (c.previous i)).2 := congrArg (fun d : Dart E => d.2) same
  cases (c.dart (c.previous i)).2 <;> simp at equal

/-- The actual side of the gap before a directed dart. -/
def boundedRimDartSide (D : PlaneDrawing G) (W : Plane ≃ₜ Plane) (high : Bool) (a : Dart E) : Bool :=
  if ∃ i, a = c.dart i then high else if a.1 ∈ c.cycleEdges then !high else
    decide (D.curve a.1 PlaneDrawing.half ∈ interior (homeomorphicClosedDisk W))

/-- An outgoing rim dart lies on the chosen side. -/
@[simp] theorem boundedRimDartSide_outgoing (D : PlaneDrawing G) (W : Plane ≃ₜ Plane) (high : Bool)
    (i : Fin c.length) : c.boundedRimDartSide D W high (c.dart i) = high := by
  simp [boundedRimDartSide,show ∃ j, c.dart i = c.dart j from ⟨i,rfl⟩]

/-- An incoming rim dart lies on the opposite side. -/
@[simp] theorem boundedRimDartSide_incoming (D : PlaneDrawing G) (W : Plane ≃ₜ Plane) (high : Bool)
    (i : Fin c.length) : c.boundedRimDartSide D W high (c.incomingPort i) = !high := by
  have notOut : ¬ ∃ j, c.incomingPort i = c.dart j := fun ⟨j,hit⟩ => c.incoming_ne_every_outgoing i j hit
  have on : (c.incomingPort i).1 ∈ c.cycleEdges := (c.edge_on_cycle_iff _).mpr ⟨i,Or.inr rfl⟩
  unfold boundedRimDartSide
  rw [ite_eq_right notOut,ite_eq_left on]

variable [DecidableEq (Dart E)] {R : RotationRows G}

end PlanarHom.MultiGraph.DirectedSimpleCycle
