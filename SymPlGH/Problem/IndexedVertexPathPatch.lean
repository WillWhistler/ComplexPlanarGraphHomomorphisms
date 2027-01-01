module

public import SymPlGH.Problem.InwardPathPatch
public import PlanarHom.PlanarTransport

/-!
# A vertex path patch indexed by actual half-edges

The geometric enumeration of a trimmed incidence set labels the
spokes and the consecutive path edges. Port positions remain the
exact positions on the original drawing.
-/

@[expose] public section

noncomputable section

open Set unitInterval
open scoped Convex

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.PlaneDrawing PlanarHom.Fisher

/-- For `p` in the closed and `q` in the open upper half-plane, the straight curve from `p` to `q`
    has positive height at every positive time. -/
theorem straightCurve_height_pos (p q : Plane) (pUpper : 0 ≤ p.2) (qUpper : 0 < q.2)
    (t : I) (used : 0 < (t : ℝ)) : 0 < (straightCurve p q t).2 := by
  change 0 < (1-(t:ℝ)) * p.2 + (t:ℝ) * q.2
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.2.2) pUpper) (mul_pos used qUpper)

namespace InwardPathPatch

variable {n : ℕ} {r : ℝ} (centre : Plane) (ports : Fin n → Plane)
    (positive : 0 < r) (sphere : ∀ i, dist (ports i) centre = r)
    (axis : ℝ) (order : StrictMono (fun i => linearProjection axis (ports i)))
    (centreUpper : 0 ≤ centre.2) (portsUpper : ∀ i, 0 < (ports i).2)

include centreUpper portsUpper in
/-- Every private point of the drawing has positive second coordinate. -/
theorem drawing_private_height (i : Fin n) :
    0 < ((drawing centre ports positive sphere axis order).point (.inr i)).2 := by
  change 0 < (straightCurve centre (ports i) PlaneDrawing.half).2
  exact straightCurve_height_pos _ _ centreUpper (portsUpper i) PlaneDrawing.half (by norm_num [PlaneDrawing.half])

include centreUpper portsUpper in
/-- At every interior time, every curve of the drawing has positive second coordinate. -/
theorem drawing_curve_height (e : Fin n ⊕ Fin (n-1)) (t : I) (inside : Inside t) :
    0 < ((drawing centre ports positive sphere axis order).curve e t).2 := by
  rcases e with i | i
  · change 0 < (straightCurve centre (ports i) (halfParameter true t)).2
    exact straightCurve_height_pos _ _ centreUpper (portsUpper i) _
      (halfParameter_inside true inside).1
  · change 0 < (straightCurve (inner centre ports (pathSource i))
      (inner centre ports (pathTarget i)) t).2
    exact straightCurve_height_pos _ _
      (drawing_private_height centre ports positive sphere axis order centreUpper portsUpper _).le
      (drawing_private_height centre ports positive sphere axis order centreUpper portsUpper _)
      t inside.1

end InwardPathPatch

namespace IndexedVertexPathPatch

variable {V E : Type} {G : MultiGraph V E}
    {D : PlaneDrawing G} {r : ℝ} (T : D.Trimming r) (order : G.IncidenceOrdering) (v : V)

/-- The ports at a vertex, indexed by position. -/
def portIndex : Fin (order.degree v) ≃ T.PortAt v := order.atVertex v

/-- The point of a port. -/
def portPoint (i : Fin (order.degree v)) : Plane := T.port (portIndex T order v i).val

/-- The `i`-th port point at `v` is the port of the dart that the rotation order lists `i`-th at
    `v`. -/
@[simp] theorem portPoint_eq (i : Fin (order.degree v)) :
    portPoint T order v i = T.port (order.darts ⟨v,i⟩) := rfl

/-- The port points lie on the sphere. -/
theorem port_sphere (i : Fin (order.degree v)) :
    dist (portPoint T order v i) (D.point v) = r :=
  T.port_distance_at v (portIndex T order v i)

/-- The indices of the path patch. -/
def index : Fin (order.degree v) ⊕ Fin (order.degree v) ≃ T.PortAt v ⊕ Fin (order.degree v) :=
  (portIndex T order v).sumCongr (Equiv.refl _)

/-- A path graph with its exact named incident ports. -/
def graph : MultiGraph (T.PortAt v ⊕ Fin (order.degree v))
    (Fin (order.degree v) ⊕ Fin (order.degree v-1)) :=
  (inwardPathPatch _).reindex (index T order v) (Equiv.refl _)

variable (radius : 0 < r) (axis : ℝ)
    (monotone : StrictMono (fun i => linearProjection axis (portPoint T order v i)))

/-- The drawing of the path patch at a vertex. -/
def drawing : PlaneDrawing (graph T order v) :=
  (InwardPathPatch.drawing (D.point v) (portPoint T order v) radius (port_sphere T order v) axis monotone).transport
    ((inwardPathPatch _).reindexEquiv (index T order v) (Equiv.refl _))

/-- The drawing sends the port point of a port `p` at `v` to the port of `p` in `T`. -/
theorem drawing_port (p : T.PortAt v) :
    (drawing T order v radius axis monotone).point (.inl p) = T.port p.val := by
  change T.port (portIndex T order v ((portIndex T order v).symm p)).val = _
  rw [Equiv.apply_symm_apply]

/-- Every private point of the local drawing at `v` lies at distance less than `r` from the point
    of `v`. -/
theorem drawing_private_dist (w : Fin (order.degree v)) :
    dist ((drawing T order v radius axis monotone).point (.inr w)) (D.point v) < r :=
  InwardPathPatch.drawing_private_inside _ _ radius (port_sphere T order v) axis monotone w

/-- At every interior time, every curve of the local drawing at `v` lies at distance less than `r`
    from the point of `v`. -/
theorem drawing_curve_dist (e : Fin (order.degree v) ⊕ Fin (order.degree v-1))
    (t : I) (inside : Inside t) :
    dist ((drawing T order v radius axis monotone).curve e t) (D.point v) < r :=
  InwardPathPatch.drawing_curve_inside _ _ radius (port_sphere T order v) axis monotone e t inside

end IndexedVertexPathPatch
end SymPlGH
