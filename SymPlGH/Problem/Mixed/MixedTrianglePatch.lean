module

public import PlanarHom.FisherTrianglePermutation
public import PlanarHom.PlanarRadialStarPatch
public import PlanarHom.PlanarTransport

/-!
# Local plane patches for mixed binary and triangle incidences

The incidence graph has one vertex for each triangle and one edge
for each of its three ports. The variable vertices keep radial
stars. A triangle vertex is replaced by its cyclic three-port
graph. A port occurrence has its own position even when two
ports of a triangle refer to the same variable.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.MixedTriangles

open PlanarHom.MultiGraph unitInterval

variable {V E R : Type} (src dst : E → V) (ports : R → Fin 3 → V)

/-- The edges of the incidence graph: binary edges and triangle ports. -/
abbrev IncidenceEdge (E R : Type) := E ⊕ (R × Fin 3)

/-- Keep binary edges, and make a spoke for each incidence of a triangle. -/
def incidenceGraph : PlanarHom.MultiGraph (V ⊕ R) (IncidenceEdge E R) where
  src := Sum.elim (Sum.inl ∘ src) (fun edge => .inl (ports edge.1 edge.2))
  dst := Sum.elim (Sum.inl ∘ dst) (fun edge => .inr edge.1)

/-- The three sides of each cycle join the original variables. -/
def expandedGraph : PlanarHom.MultiGraph V (IncidenceEdge E R) where
  src := Sum.elim src (fun edge => ports edge.1 edge.2)
  dst := Sum.elim dst (fun edge => ports edge.1 (finRotate 3 edge.2))

variable {src dst ports} {d : PlaneDrawing (incidenceGraph src dst ports)} {radius : ℝ}
variable (cut : d.Trimming radius)

def trianglePort (u : R) (i : Fin 3) : cut.PortAt (.inr u) :=
  ⟨(.inr (u,i),true), rfl⟩

/-- The three ports of a triangle in order. -/
def trianglePortOrder (u : R) : Fin 3 ≃ cut.PortAt (.inr u) :=
  Equiv.ofBijective (trianglePort cut u) ⟨by
    intro i j h
    exact congrArg Prod.snd (Sum.inr_injective (congrArg (fun p => p.val.1) h)), by
    rintro ⟨⟨e | ⟨v,i⟩, b⟩, atVertex⟩
    · cases b <;> cases atVertex
    · cases b
      · cases atVertex
      · cases Sum.inr_injective atVertex
        exact ⟨i,rfl⟩⟩

/-- The port order of a triangle reads its incidence darts. -/
@[simp] theorem trianglePortOrder_val (u : R) (i : Fin 3) :
    (trianglePortOrder cut u i).val = (.inr (u,i),true) :=
  rfl

/-- The new vertices of the patch at a vertex. -/
def PatchVertex : V ⊕ R → Type
  | .inl _ => Unit
  | .inr _ => Empty

/-- The edges of the patch at a vertex. -/
def PatchEdge : V ⊕ R → Type
  | .inl v => cut.PortAt (.inl v)
  | .inr _ => Fin 3

def patchPortEquiv (u : R) :
    Fin 3 ≃ cut.PortAt (.inr u) ⊕ PatchVertex (.inr u : V ⊕ R) :=
  (trianglePortOrder cut u).trans (Equiv.sumEmpty _ Empty).symm

/-- The local patch graph at a vertex. -/
def patchGraph (v : V ⊕ R) : PlanarHom.MultiGraph
    (cut.PortAt v ⊕ PatchVertex v) (PatchEdge cut v) :=
  match v with
  | .inl v => cut.radialStarGraph (.inl v)
  | .inr u => PlanarHom.Fisher.triangle.reindex (patchPortEquiv cut u) (finRotate 3)

/-- In the patch of a triangle, edge `i` starts at the `i`-th port of the triangle. -/
@[simp] theorem patchGraph_triangle_src (u : R) (i : Fin 3) :
    (patchGraph cut (.inr u)).src i = .inl (trianglePortOrder cut u i) := by
  fin_cases i <;> rfl

/-- In the patch of a triangle, edge `i` ends at the next port of the triangle in cyclic order. -/
@[simp] theorem patchGraph_triangle_dst (u : R) (i : Fin 3) :
    (patchGraph cut (.inr u)).dst i = .inl (trianglePortOrder cut u (finRotate 3 i)) := by
  fin_cases i <;> rfl

/-- The vertices of the patched graph. -/
abbrev PatchedVertex (E R V : Type) :=
  (IncidenceEdge E R × Bool) ⊕ Σ v : V ⊕ R, PatchVertex v

/-- The edges of the patched graph. -/
abbrev PatchedEdge :=
  IncidenceEdge E R ⊕ Σ v : V ⊕ R, PatchEdge cut v

/-- The patched graph. -/
def patchedGraph : PlanarHom.MultiGraph (PatchedVertex E R V) (PatchedEdge cut) :=
  cut.assembledGraph PatchVertex (PatchEdge cut) (patchGraph cut)

/-- The literal assembly keeps the old variable centres and
the trimmed parts of their incident edges. -/
theorem exists_patchedGraph_drawing
    (positive : 0 < radius)
    (small : ∀ v p, p ∈ d.forbidden v → 4 * radius < dist p (d.point v)) :
    ∃ D : PlaneDrawing (patchedGraph cut),
      (∀ p, D.point (.inl p) = cut.port p) ∧
      (∀ v, D.point (.inr ⟨.inl v,()⟩) = d.point (.inl v)) ∧
      (∀ e, D.curve (.inl e) = cut.trimmedCurve e) ∧
      (∀ v (p : cut.PortAt (.inl v)), D.curve (.inr ⟨.inl v,p⟩) =
        PlanarHom.Fisher.straightCurve (d.point (.inl v)) (cut.port p.val)) ∧
      (∀ u i t, Inside t → dist (D.curve (.inr ⟨.inr u,i⟩) t) (d.point (.inr u)) ≤ radius) := by
  let portsAt (u : R) (i : Fin 3) := cut.port (trianglePortOrder cut u i).val
  have resources (u : R) := PlanarHom.Fisher.exists_triangleDrawing_at_ports
    (portsAt u) (cut.port_injective.comp
      (Subtype.val_injective.comp (trianglePortOrder cut u).injective))
    (d.point (.inr u)) radius positive
    (fun i => cut.port_distance_at (.inr u) (trianglePortOrder cut u i))
  choose tri triPort triBound using resources
  let patchDraw (v : V ⊕ R) : PlaneDrawing (patchGraph cut v) :=
    match v with
    | .inl v => cut.radialStarDrawing (.inl v) positive
    | .inr u => (tri u).transport
        (PlanarHom.Fisher.triangle.reindexEquiv (patchPortEquiv cut u) (finRotate 3))
  have hport (v : V ⊕ R) (p : cut.PortAt v) : (patchDraw v).point (.inl p) = cut.port p.val := by
    cases v with
    | inl v => exact cut.radialStar_port (.inl v) positive p
    | inr u =>
      let i := (trianglePortOrder cut u).symm p
      have index : patchPortEquiv cut u i = .inl p :=
        congrArg Sum.inl ((trianglePortOrder cut u).apply_symm_apply p)
      have h := triPort u i
      change (tri u).point ((patchPortEquiv cut u).symm (.inl p)) = cut.port p.val
      rw [← index, Equiv.symm_apply_apply, h]
      exact congrArg (fun p : cut.PortAt (.inr u) => cut.port p.val)
        ((trianglePortOrder cut u).apply_symm_apply p)
  have hprivate (v : V ⊕ R) (w : PatchVertex v) :
      dist ((patchDraw v).point (.inr w)) (d.point v) ≤ radius := by
    cases v with
    | inl v => exact (cut.radialStar_private_inside (.inl v) positive w).le
    | inr u => exact w.elim
  have hcurve (v : V ⊕ R) (e : PatchEdge cut v) (t : I) (ht : Inside t) :
      dist ((patchDraw v).curve e t) (d.point v) ≤ radius := by
    cases v with
    | inl v => exact (cut.radialStar_curve_inside (.inl v) positive e t ht).le
    | inr u => exact triBound u ((finRotate 3).symm e) t
  let assembled := cut.assembledDrawingInClosedBalls PatchVertex (PatchEdge cut)
    (patchGraph cut) positive small patchDraw hport hprivate hcurve
  exact ⟨assembled,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ _ => rfl,
    fun u i t ht => hcurve (.inr u) i t ht⟩

/-- The radial and triangular patches are drawn at the exact old ports. -/
theorem patchedGraph_planar
    (positive : 0 < radius)
    (small : ∀ v p, p ∈ d.forbidden v → 4 * radius < dist p (d.point v)) :
    (patchedGraph cut).Planar := by
  obtain ⟨D,_⟩ := exists_patchedGraph_drawing cut positive small
  exact ⟨D⟩

end SymPlGH.MixedTriangles
