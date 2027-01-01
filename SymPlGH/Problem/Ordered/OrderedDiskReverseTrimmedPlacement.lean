module

public import SymPlGH.Problem.Ordered.OrderedDiskTrimmedPlacement
public import PlanarHom.PlaneDrawingMap

/-!
# Place an ordered disk in either orientation of its measured cut

Reflecting a drawing leaves the graph, labels and named attachment
vertices intact. The reflected chart therefore also supplies the
prescribed port placement when the measured heights decrease.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.OrderedBoundaryDrawing

open PlanarHom PlanarHom.MultiGraph PlanarHom.CirclePoleChart
open PlanarHom.RadialPottsAssemblyGeometry unitInterval
open scoped Classical

variable {V E X A : Type} {n : ℕ}
variable {inner : MultiGraph (Fin n ⊕ V) E} {outer : MultiGraph X A}
variable {D : PlaneDrawing outer} {r : ℝ}

/-- Place the same ordered graph in a decreasing cut by reflecting
its drawing and undoing the temporary port numbering. -/
theorem exists_placed_at_trimmed_ports_reverse (disk : OrderedBoundaryDrawing inner)
    (cut : D.Trimming r) (v : X) (positive : 0 < r) (ports : Fin n ≃ cut.PortAt v)
    (pole : Plane) (unit : rayLength pole = 1)
    (avoids : ∀ i, cut.squarePortDirection v (ports i) ≠ pole)
    (order : StrictAnti (fun i => height pole (cut.squarePortDirection v (ports i)))) :
    ∃ P : PlaneDrawing inner,
      (∀ i, P.point (.inl i) = cut.port (ports i).val) ∧
      (∀ w, dist (P.point (.inr w)) (D.point v) ≤ r) ∧
      ∀ e t, Inside t → dist (P.curve e t) (D.point v) < r := by
  let index := (Fin.revPerm (n := n)).sumCongr (Equiv.refl V)
  let numbered := inner.reindexEquiv index (Equiv.refl E)
  let mirrored := PlanarHom.HardcoreLogicGadgets.mapPlaneDrawing (disk.drawing.transport numbered)
    RootHalfPlaneDrawing.reflect RootHalfPlaneDrawing.reflect_injective
  let reversed : OrderedBoundaryDrawing (inner.reindex index (Equiv.refl E)) := by
    refine ⟨mirrored,fun i => disk.boundaryAxis i.rev,?_,disk.privateVertices,disk.privateCurves⟩
    intro i j increasing
    change -(disk.drawing.point (.inl i.rev)).1 < -(disk.drawing.point (.inl j.rev)).1
    exact neg_lt_neg (disk.boundaryOrder (Fin.rev_lt_rev.mpr increasing))
  let reversedPorts := (Fin.revPerm (n := n)).trans ports
  have sorted : StrictMono (fun i => height pole (cut.squarePortDirection v (reversedPorts i))) := by
    intro i j increasing
    exact order (Fin.rev_lt_rev.mpr increasing)
  obtain ⟨placed,read,bound,inside⟩ := reversed.exists_placed_at_trimmed_ports cut v positive
    reversedPorts pole unit (fun i => avoids i.rev) sorted
  refine ⟨placed.transport numbered.symm,?_,bound,inside⟩
  intro i
  have atPort := read i.rev
  change placed.point (.inl i.rev) = cut.port (ports i.rev.rev).val at atPort
  rw [Fin.rev_rev] at atPort
  exact atPort

end SymPlGH.OrderedBoundaryDrawing
