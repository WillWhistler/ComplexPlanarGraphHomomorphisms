module

public import SymPlGH.Structure.Primary.PlaneNetwork
public import SymPlGH.Problem.Selected.SelectedSubdivision
public import SymPlGH.Problem.BoundaryRibbon
public import SymPlGH.Problem.Ordered.OrderedRootedAttachment
public import PlanarHom.FisherTrianglePermutation

/-!
# The realized graph of a plane network and its ordered drawing

See Section 10. A plane network carries one edge per edge kind. Its realized
graph subdivides every path edge at a new middle vertex, orients every edge from the row
to the column and replaces each edge by as many parallel copies as its exponent. On an
ordered drawing of the network without the apex these three steps are the
selected subdivision, a reorientation of curves and the replication of occurrences, so
the realized graph has an ordered drawing with the same ports.

* `PlaneNetwork.realGraph`: vertices `(Fin n ⊕ V) ⊕ Site` with `Site` the path edges,
  edges `Σ e : E ⊕ Site, Fin (count e)`.
* `PlaneNetwork.realSide`: the side of every realized vertex; every realized edge runs
  from side `false` to side `true` (`realSide_src`, `realSide_dst`).
* `PlaneNetwork.real_ordered`: an ordered port drawing of the realized graph from an
  ordered drawing of the network without the apex.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Structure.Primary

open SymPlGH SymPlGH.TwoSorted PlanarHom PlanarHom.MultiGraph
open scoped Classical BigOperators

variable {l r : ℕ}

namespace PlaneNetwork

variable {P : Presentation l r} {n : ℕ} (N : PlaneNetwork P n)

/-- The edges realized through a middle vertex. -/
def IsPath (e : N.E) : Prop := ∃ α β, N.kind e = .path α β

/-- The middle vertices of the path edges. -/
abbrev Site := SymPlGH.SelectedSubdivision.Sites N.IsPath

/-- The realized vertices: ports, private vertices and the middle vertices of paths. -/
abbrev RVertex := (Fin n ⊕ N.V) ⊕ N.Site

/-- The network without the apex with every path edge subdivided. -/
def subGraph : MultiGraph N.RVertex (N.E ⊕ N.Site) :=
  SymPlGH.SelectedSubdivision.graph N.IsPath (baseGraph N.src N.dst)

/-- The side of a realized vertex; a middle vertex lies on the other side. -/
def realSide : N.RVertex → Bool :=
  Sum.elim N.side (fun s => !N.side (N.src s.val))

/-- Which subdivided edges run from a column to a row and are reversed. -/
def flip : N.E ⊕ N.Site → Bool
  | .inl e => decide (N.IsPath e ∧ N.side (N.src e) = true)
  | .inr s => decide (N.side (N.src s.val) = false)

/-- The subdivided network with every edge oriented from the row to the column. -/
def orientedGraph : MultiGraph N.RVertex (N.E ⊕ N.Site) where
  src e := if N.flip e then N.subGraph.dst e else N.subGraph.src e
  dst e := if N.flip e then N.subGraph.src e else N.subGraph.dst e

/-- The number of parallel copies of a subdivided edge: its exponent. -/
def count : N.E ⊕ N.Site → ℕ
  | .inl e => (N.kind e).ends.1
  | .inr s => (N.kind s.val).ends.2

/-- **The realized graph** of the network. -/
def realGraph : MultiGraph N.RVertex (Σ e : N.E ⊕ N.Site, Fin (N.count e)) :=
  N.orientedGraph.replicateOccurrences N.count

/-- An edge of path kind is a path edge. -/
theorem isPath_of_kind {e : N.E} {α β : ℕ} (h : N.kind e = .path α β) : N.IsPath e := ⟨α, β, h⟩

/-- An edge of direct kind is not a path edge. -/
theorem not_isPath_of_kind {e : N.E} {p : ℕ} (h : N.kind e = .direct p) : ¬ N.IsPath e := by
  rintro ⟨α, β, h'⟩
  rw [h] at h'
  cases h'

/-- Direct edges start on the left side. -/
theorem side_src_of_direct {e : N.E} {p : ℕ} (h : N.kind e = .direct p) :
    N.side (N.src e) = false := by
  have := N.kindSides e
  rw [h] at this
  exact this.1

/-- Direct edges end on the right side. -/
theorem side_dst_of_direct {e : N.E} {p : ℕ} (h : N.kind e = .direct p) :
    N.side (N.dst e) = true := by
  have := N.kindSides e
  rw [h] at this
  exact this.2

/-- Path edges stay on one side. -/
theorem side_dst_of_isPath {e : N.E} (h : N.IsPath e) : N.side (N.dst e) = N.side (N.src e) := by
  obtain ⟨α, β, k⟩ := h
  have := N.kindSides e
  rw [k] at this
  exact this.symm

/-- Each original edge of the subdivided graph starts at its source. -/
theorem subGraph_src_inl (e : N.E) : N.subGraph.src (.inl e) = .inl (N.src e) := rfl

/-- Each original edge of the subdivided graph ends at its site if it is a path edge, and at its
    target otherwise. -/
theorem subGraph_dst_inl (e : N.E) :
    N.subGraph.dst (.inl e) = if h : N.IsPath e then .inr ⟨e, h⟩ else .inl (N.dst e) := rfl

/-- Each site edge starts at its site. -/
theorem subGraph_src_inr (s : N.Site) : N.subGraph.src (.inr s) = .inr s := rfl

/-- Each site edge ends at the target of its path edge. -/
theorem subGraph_dst_inr (s : N.Site) : N.subGraph.dst (.inr s) = .inl (N.dst s.val) := rfl

/-- Every oriented edge leaves a row. -/
theorem realSide_orientedSrc (e : N.E ⊕ N.Site) : N.realSide (N.orientedGraph.src e) = false := by
  rcases e with e | s
  · by_cases hp : N.IsPath e
    · by_cases hs : N.side (N.src e) = true
      · have fl : N.flip (.inl e) = true := by simp [flip, hp, hs]
        simp only [orientedGraph, fl, ite_true, subGraph_dst_inl, dite_eq_left hp, realSide,
          Sum.elim_inr, hs, Bool.not_true]
      · have fl : N.flip (.inl e) = false := by simp [flip, hs]
        simp only [orientedGraph, fl, Bool.false_eq_true, ite_false, subGraph_src_inl, realSide,
          Sum.elim_inl]
        simpa using hs
    · have fl : N.flip (.inl e) = false := by simp [flip, hp]
      obtain ⟨p, hk⟩ : ∃ p, N.kind e = .direct p := by
        rcases hk : N.kind e with p | ⟨α, β⟩
        · exact ⟨p, rfl⟩
        · exact absurd (N.isPath_of_kind hk) hp
      simp only [orientedGraph, fl, Bool.false_eq_true, ite_false, subGraph_src_inl, realSide,
        Sum.elim_inl]
      exact N.side_src_of_direct hk
  · by_cases hs : N.side (N.src s.val) = false
    · have fl : N.flip (.inr s) = true := by simp [flip, hs]
      simp only [orientedGraph, fl, ite_true, subGraph_dst_inr, realSide, Sum.elim_inl]
      rw [N.side_dst_of_isPath s.property, hs]
    · have fl : N.flip (.inr s) = false := by simp [flip, hs]
      simp only [orientedGraph, fl, Bool.false_eq_true, ite_false, subGraph_src_inr, realSide,
        Sum.elim_inr]
      simpa using hs

/-- Every oriented edge enters a column. -/
theorem realSide_orientedDst (e : N.E ⊕ N.Site) : N.realSide (N.orientedGraph.dst e) = true := by
  rcases e with e | s
  · by_cases hp : N.IsPath e
    · by_cases hs : N.side (N.src e) = true
      · have fl : N.flip (.inl e) = true := by simp [flip, hp, hs]
        simp only [orientedGraph, fl, ite_true, subGraph_src_inl, realSide, Sum.elim_inl]
        exact hs
      · have fl : N.flip (.inl e) = false := by simp [flip, hs]
        simp only [orientedGraph, fl, Bool.false_eq_true, ite_false, subGraph_dst_inl, dite_eq_left hp,
          realSide, Sum.elim_inr]
        simpa using hs
    · have fl : N.flip (.inl e) = false := by simp [flip, hp]
      obtain ⟨p, hk⟩ : ∃ p, N.kind e = .direct p := by
        rcases hk : N.kind e with p | ⟨α, β⟩
        · exact ⟨p, rfl⟩
        · exact absurd (N.isPath_of_kind hk) hp
      simp only [orientedGraph, fl, Bool.false_eq_true, ite_false, subGraph_dst_inl, dite_eq_right hp,
        realSide, Sum.elim_inl]
      exact N.side_dst_of_direct hk
  · by_cases hs : N.side (N.src s.val) = false
    · have fl : N.flip (.inr s) = true := by simp [flip, hs]
      simp only [orientedGraph, fl, ite_true, subGraph_src_inr, realSide, Sum.elim_inr]
      simp [hs]
    · have fl : N.flip (.inr s) = false := by simp [flip, hs]
      simp only [orientedGraph, fl, Bool.false_eq_true, ite_false, subGraph_dst_inr, realSide,
        Sum.elim_inl]
      rw [N.side_dst_of_isPath s.property]
      simpa using hs

/-- Every real edge starts on side false. -/
theorem realSide_src (e : Σ e : N.E ⊕ N.Site, Fin (N.count e)) :
    N.realSide (N.realGraph.src e) = false := N.realSide_orientedSrc e.1

/-- Every real edge ends on side true. -/
theorem realSide_dst (e : Σ e : N.E ⊕ N.Site, Fin (N.count e)) :
    N.realSide (N.realGraph.dst e) = true := N.realSide_orientedDst e.1

/-- The ports of the realized graph. -/
def realPorts : Fin n ↪ N.RVertex :=
  (Function.Embedding.inl : Fin n ↪ Fin n ⊕ N.V).trans Function.Embedding.inl

/-- **An ordered drawing of the realized graph** from an ordered drawing of the network
without the apex. -/
theorem real_ordered (D : OrderedBoundaryDrawing (baseGraph N.src N.dst)) :
    Nonempty (OrderedPortDrawing N.realGraph N.realPorts) := by
  let sub := SymPlGH.SelectedSubdivision.drawing N.IsPath D.drawing
  have subPoint : sub.point = Sum.elim D.drawing.point (fun e => D.drawing.curve e.val PlaneDrawing.half) :=
    rfl
  have subNonneg (v : N.RVertex) : 0 ≤ (sub.point v).2 := by
    rcases v with (i | v) | e
    · rw [subPoint]; simp [D.boundaryAxis]
    · rw [subPoint]; exact (D.privateVertices v).le
    · rw [subPoint]; exact (D.privateCurves e.val PlaneDrawing.half PlaneDrawing.half_inside).le
  have subCurves (e : N.E ⊕ N.Site) (t : unitInterval) (ht : Inside t) : 0 < (sub.curve e t).2 :=
    D.privateCurves _ _ (SymPlGH.SelectedSubdivision.parameter_inside N.IsPath e t ht)
  let ori : PlaneDrawing N.orientedGraph :=
    sub.reorient N.flip (fun e => by simp only [orientedGraph]; rfl) (fun e => by simp only [orientedGraph]; rfl)
  have oriPoint : ori.point = sub.point := rfl
  have oriCurves (e : N.E ⊕ N.Site) (t : unitInterval) (ht : Inside t) : 0 < (ori.curve e t).2 :=
    subCurves e _ (PlaneDrawing.orientedTime_inside (N.flip e) t ht)
  obtain ⟨out, same, inside⟩ := ori.exists_replicateDrawing_upperHalfPlane
    (fun v => by rw [oriPoint]; exact subNonneg v) oriCurves N.count
  refine ⟨⟨out, fun v => by rw [same, oriPoint]; exact subNonneg v, inside, fun i => ?_, ?_⟩⟩
  · rw [same, oriPoint, subPoint]
    simp [realPorts, D.boundaryAxis]
  · intro i j less
    rw [same, oriPoint, subPoint]
    simpa [realPorts] using D.boundaryOrder less

end PlaneNetwork

end SymPlGH.Structure.Primary
