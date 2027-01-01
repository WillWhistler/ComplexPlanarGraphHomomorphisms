module

public import SymPlGH.Problem.Ordered.OrderedCirclePlacement
public import SymPlGH.Problem.AdjacentPairGraph
public import PlanarHom.PlanarTrimmedSquarePort
public import PlanarHom.PlanarVertexPatchAssembly

/-!
# Place an ordered graph at the measured ports of a trimmed vertex

The chosen cut must order the actual host directions by the disk's
port indices. The placement then gives the exact named host points
and keeps every private point and curve inside the vertex ball.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.OrderedBoundaryDrawing

open PlanarHom PlanarHom.MultiGraph PlanarHom.CirclePoleChart PlanarHom.DiskSquareMap
open PlanarHom.RadialPottsAssemblyGeometry unitInterval
open scoped Classical

variable {V E X A : Type} {n : ℕ}
variable {inner : MultiGraph (Fin n ⊕ V) E} {outer : MultiGraph X A}
variable {D : PlaneDrawing outer} {r : ℝ}

/-- A disk of the given arity fits the actual trimmed host cut when the
prescribed numbering is increasing in one circle pole chart. -/
theorem exists_placed_at_trimmed_ports (disk : OrderedBoundaryDrawing inner)
    (cut : D.Trimming r) (v : X) (positive : 0 < r) (ports : Fin n ≃ cut.PortAt v)
    (pole : Plane) (unit : rayLength pole = 1)
    (avoids : ∀ i, cut.squarePortDirection v (ports i) ≠ pole)
    (order : StrictMono (fun i => height pole (cut.squarePortDirection v (ports i)))) :
    ∃ P : PlaneDrawing inner,
      (∀ i, P.point (.inl i) = cut.port (ports i).val) ∧
      (∀ w, dist (P.point (.inr w)) (D.point v) ≤ r) ∧
      ∀ e t, Inside t → dist (P.curve e t) (D.point v) < r := by
  let direction (i : Fin n) := cut.squarePortDirection v (ports i)
  let bare : OrderedPortDrawing inner (Function.Embedding.inl : Fin n ↪ Fin n ⊕ V) :=
    ⟨disk.drawing,by
      rintro (i | w)
      · exact (disk.boundaryAxis i).ge
      · exact (disk.privateVertices w).le,
      disk.privateCurves,disk.boundaryAxis,disk.boundaryOrder⟩
  obtain ⟨H,vertices,curves,boundary⟩ := bare.exists_placed_on_circle 0 pole zero_lt_one unit
    direction (fun i => cut.squarePortDirection_circle v positive (ports i)) avoids order
  let placed := H.mapSquareDisk.placeInBall (D.point v) positive
  refine ⟨placed,?_,?_,?_⟩
  · intro i
    have read := boundary i
    change H.point (.inl i) = MultiGraph.placeInBall 0 1 (direction i) at read
    have loc : H.point (.inl i) = direction i := by simpa [MultiGraph.placeInBall] using read
    change MultiGraph.placeInBall (D.point v) r (squareMap (H.point (.inl i))) = _
    rw [loc]
    exact cut.squarePortDirection_position v positive (ports i)
  · intro w
    change dist (MultiGraph.placeInBall (D.point v) r (squareMap (H.point (.inr w)))) (D.point v) ≤ r
    rw [dist_placeInBall_center _ _ positive.le,norm_squareMap]
    have bounded := vertices (.inr w)
    change rayLength (H.point (.inr w) - 0) ≤ 1 at bounded
    rw [sub_zero] at bounded
    exact mul_le_of_le_one_right positive.le bounded
  · intro e t inside
    change dist (MultiGraph.placeInBall (D.point v) r (squareMap (H.curve e t))) (D.point v) < r
    rw [dist_placeInBall_center _ _ positive.le,norm_squareMap]
    have bounded := curves e t inside
    rw [sub_zero] at bounded
    exact mul_lt_of_lt_one_right positive bounded

end SymPlGH.OrderedBoundaryDrawing
