module

public import SymPlGH.Statement.PlanarCountingCore

/-!
# Relabeling crossing-free drawings

Vertex and edge names do not affect whether a finite multigraph has a
crossing-free plane drawing. The transport retains loops, parallel edge
occurrences and isolated vertices.
-/

@[expose] public section

namespace PlanarCounting.Statement

/-- Relabel both vertices and edge occurrences of a multigraph. -/
def MultiGraph.relabel {V V' E E' : Type}
    (G : MultiGraph V E) (vertices : V ≃ V') (edges : E ≃ E') :
    MultiGraph V' E' where
  src edge := vertices (G.src (edges.symm edge))
  dst edge := vertices (G.dst (edges.symm edge))

/-- Transport a plane drawing along bijective vertex and edge labels. -/
def PlaneDrawing.relabel {V V' E E' : Type}
    {G : MultiGraph V E} (d : PlaneDrawing G)
    (vertices : V ≃ V') (edges : E ≃ E') :
    PlaneDrawing (G.relabel vertices edges) where
  point vertex := d.point (vertices.symm vertex)
  point_injective := d.point_injective.comp vertices.symm.injective
  curve edge := d.curve (edges.symm edge)
  curve_zero edge := by
    simp [MultiGraph.relabel, d.curve_zero]
  curve_one edge := by
    simp [MultiGraph.relabel, d.curve_one]
  interior_injective edge edge' s t hs ht hcurve := by
    obtain ⟨heq, hst⟩ :=
      d.interior_injective (edges.symm edge) (edges.symm edge')
        s t hs ht hcurve
    exact ⟨edges.symm.injective heq, hst⟩
  interior_avoids edge t ht vertex :=
    d.interior_avoids (edges.symm edge) t ht (vertices.symm vertex)

/-- Renaming the vertices and edges of a plane multigraph by bijections gives a plane multigraph. -/
theorem MultiGraph.IsPlane.relabel {V V' E E' : Type}
    {G : MultiGraph V E} (h : G.IsPlane)
    (vertices : V ≃ V') (edges : E ≃ E') :
    (G.relabel vertices edges).IsPlane := by
  obtain ⟨drawing⟩ := h
  exact ⟨drawing.relabel vertices edges⟩

/-- Recover a plane drawing after undoing bijective labels. -/
theorem MultiGraph.IsPlane.of_relabel {V V' E E' : Type}
    {G : MultiGraph V E} (vertices : V ≃ V') (edges : E ≃ E')
    (h : (G.relabel vertices edges).IsPlane) : G.IsPlane := by
  have h' := h.relabel vertices.symm edges.symm
  convert h' using 1
  cases G with
  | mk src dst =>
    simp only [MultiGraph.relabel]
    congr 1 <;> funext edge <;> simp

end PlanarCounting.Statement
