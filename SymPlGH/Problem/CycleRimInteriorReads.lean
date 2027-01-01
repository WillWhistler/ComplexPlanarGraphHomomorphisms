module

public import SymPlGH.Problem.Measured.MeasuredPlaneDrawing
public import SymPlGH.Problem.OrientedCycleDisk
public import SymPlGH.Problem.Numbered.NumberedCycleSideOrder
public import PlanarHom.PlaneDrawingSelectedSubgraphGeometry
public import Mathlib.Topology.Order.DenselyOrdered
public import SymPlGH.Problem.RedexDiskGluing
public import SymPlGH.Source.Map.MapRimSector

/-!
# Compare original midpoint sides to measured rim sectors

The side of a nonrim occurrence is constant in its open part. At a rim
vertex the exact angular order of the printed ports reads the side of
that whole occurrence. One orientation of the bounded side works around
the entire directed rim.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.DirectedSimpleCycle

open Kasteleyn PlanarityLRRealization PlaneDrawing RadialPottsAssemblyGeometry CirclePoleChart Set unitInterval
open SymPlGH.Bridge.RotationWheel SymPlGH.Source
open scoped Classical

variable {V E : Type} {G : MultiGraph V E} (c : DirectedSimpleCycle G)

/-- The edge of a dart lies on the cycle exactly when the dart is the outgoing dart or the incoming
    port of some cycle position. -/
theorem edge_on_cycle_iff (a : Dart E) : a.1 ∈ c.cycleEdges ↔
    ∃ i, a = c.dart i ∨ a = c.incomingPort i := by
  classical
  constructor
  · intro on
    obtain ⟨i,_,edge⟩ := Finset.mem_image.mp on
    by_cases directs : a.2 = (c.dart i).2
    · exact ⟨i,Or.inl (Prod.ext edge.symm directs)⟩
    · refine ⟨c.next i,Or.inr ?_⟩
      have prev : c.previous (c.next i) = i := (finRotate c.length).symm_apply_apply i
      unfold incomingPort
      rw [prev]
      exact Prod.ext edge.symm (by cases b : a.2 <;> cases d : (c.dart i).2 <;> simp_all)
  · rintro ⟨i,rfl | rfl⟩
    · exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    · exact Finset.mem_image.mpr ⟨c.previous i,Finset.mem_univ _,rfl⟩

variable [DecidableEq (Dart E)] {R : RotationRows G}

/-- The row position of the outgoing rim dart at a cycle vertex. -/
def rimOutgoingIndex (i : Fin c.length) : Fin (R.row (c.vertex i)).length :=
  (rowPort R (c.vertex i)).symm ⟨c.dart i,c.tail_eq i⟩

/-- The row position of the incoming rim dart at a cycle vertex. -/
def rimIncomingIndex (i : Fin c.length) : Fin (R.row (c.vertex i)).length :=
  (rowPort R (c.vertex i)).symm ⟨c.incomingPort i,c.incomingPort_tail i⟩

/-- The row port at the rim outgoing index of the `i`-th cycle vertex is the dart of `i`. -/
@[simp] theorem rimOutgoingIndex_reads (i : Fin c.length) :
    (rowPort R (c.vertex i) (c.rimOutgoingIndex (R := R) i)).val = c.dart i := by
  simp [rimOutgoingIndex]

/-- The row port at the rim incoming index of the `i`-th cycle vertex is the incoming port of `i`. -/
@[simp] theorem rimIncomingIndex_reads (i : Fin c.length) :
    (rowPort R (c.vertex i) (c.rimIncomingIndex (R := R) i)).val = c.incomingPort i := by
  simp [rimIncomingIndex]

end PlanarHom.MultiGraph.DirectedSimpleCycle
