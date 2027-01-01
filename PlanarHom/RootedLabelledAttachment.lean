module

public import PlanarHom.RootedAttachmentDegree
public import SymPlGH.Problem.ConjugateEdgeOddParity

/-!
# Rooted attachments with fixed edge labels

The labelled code has the same vertex and edge incidences as the
unlabelled rooted attachment. Planarity and even degree therefore pass
through its incidence equivalence, independently of edge weights.
-/

@[expose] public section

noncomputable section
namespace PlanarHom.RootedCodeMachines
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open SymPlGH.ConjugateInterpolation
open scoped Classical

/-- Preserve the rooted graph's edge occurrences while assigning each a fixed
binary label. -/
def labelledNewEdges {n m bt : ℕ}
    (H : RootedGraph (Fin n) (Fin m))
    (labels : Fin m → Fin bt) (p : ℕ × MixedCode) :
    List (ℕ × ℕ × ℕ) :=
  List.ofFn fun e =>
    (endpoint p.2.vertices p.1 (H.src e),
      endpoint p.2.vertices p.1 (H.dst e), (labels e).val)

def attachLabelled {n m bt : ℕ}
    (H : RootedGraph (Fin n) (Fin m))
    (labels : Fin m → Fin bt) (p : ℕ × MixedCode) : MixedCode :=
  ⟨p.2.vertices + n, p.2.edges ++ labelledNewEdges H labels p, p.2.unaries⟩

@[simp] theorem attachLabelled_vertices {n m bt : ℕ}
    (H : RootedGraph (Fin n) (Fin m))
    (labels : Fin m → Fin bt) (p : ℕ × MixedCode) :
    (attachLabelled H labels p).vertices = p.2.vertices + n := rfl

@[simp] theorem attachLabelled_edges_length {n m bt : ℕ}
    (H : RootedGraph (Fin n) (Fin m))
    (labels : Fin m → Fin bt) (p : ℕ × MixedCode) :
    (attachLabelled H labels p).edges.length = p.2.edges.length + m := by
  simp [attachLabelled, labelledNewEdges]

/-- Every added edge has a valid endpoint and fixed in-range label. -/
theorem attachLabelled_valid {n m bt ut : ℕ}
    (H : RootedGraph (Fin n) (Fin m))
    (labels : Fin m → Fin bt) (p : ℕ × MixedCode)
    (hg : p.2.Valid bt ut) (hr : p.1 < p.2.vertices) :
    (attachLabelled H labels p).Valid bt ut := by
  constructor
  · intro edge hedge
    rcases List.mem_append.mp hedge with hedge | hedge
    · have h := hg.1 edge hedge
      exact ⟨h.1.trans_le (Nat.le_add_right _ _),
        h.2.1.trans_le (Nat.le_add_right _ _), h.2.2⟩
    · obtain ⟨index, rfl⟩ := List.mem_ofFn.mp hedge
      exact ⟨endpoint_lt _ _ hr _, endpoint_lt _ _ hr _,
        (labels index).isLt⟩
  · intro unary hunary
    have h := hg.2 unary hunary
    exact ⟨h.1.trans_le (Nat.le_add_right _ _), h.2⟩

def labelledEdgeEquiv {n m bt : ℕ}
    (H : RootedGraph (Fin n) (Fin m))
    (labels : Fin m → Fin bt) (p : ℕ × MixedCode) :
    Fin p.2.edges.length ⊕ Fin m ≃
      Fin (attachLabelled H labels p).edges.length :=
  finSumFinEquiv.trans (finCongr (attachLabelled_edges_length H labels p).symm)

theorem attachLabelled_get_old {n m bt : ℕ}
    (H : RootedGraph (Fin n) (Fin m))
    (labels : Fin m → Fin bt) (p : ℕ × MixedCode)
    (edge : Fin p.2.edges.length) :
    (attachLabelled H labels p).edges.get
      (labelledEdgeEquiv H labels p (.inl edge)) =
      p.2.edges.get edge := by
  have hi : ((labelledEdgeEquiv H labels p (.inl edge)) : ℕ) = edge.val := rfl
  change (p.2.edges ++ labelledNewEdges H labels p)[(labelledEdgeEquiv H labels p (.inl edge)).val] =
    p.2.edges[edge.val]
  simpa only [hi] using
    (List.getElem_append_left (as := p.2.edges)
      (bs := labelledNewEdges H labels p) edge.isLt)

theorem attachLabelled_get_new {n m bt : ℕ}
    (H : RootedGraph (Fin n) (Fin m))
    (labels : Fin m → Fin bt) (p : ℕ × MixedCode)
    (edge : Fin m) :
    (attachLabelled H labels p).edges.get
      (labelledEdgeEquiv H labels p (.inr edge)) =
      (endpoint p.2.vertices p.1 (H.src edge),
        endpoint p.2.vertices p.1 (H.dst edge),
        (labels edge).val) := by
  have hi : ((labelledEdgeEquiv H labels p (.inr edge)) : ℕ) =
      p.2.edges.length + edge.val := rfl
  change (p.2.edges ++ labelledNewEdges H labels p)[(labelledEdgeEquiv H labels p (.inr edge)).val] = _
  simp [hi, labelledNewEdges]

/-- The labelled printed graph has exactly the rooted attachment's
unlabelled incidences. -/
def attachLabelledIncidenceEquiv {n m bt ut : ℕ}
    (H : RootedGraph (Fin n) (Fin m))
    (labels : Fin m → Fin bt) (g : MixedCode)
    (hg : g.Valid bt ut) (root : Fin g.vertices) :
    MultiGraph.IncidenceEquiv ((g.toMultiGraph hg).attachRooted H root)
      ((attachLabelled H labels (root.val, g)).toMultiGraph
        (attachLabelled_valid H labels _ hg root.isLt)) where
  vertex := finSumFinEquiv
  edge := labelledEdgeEquiv H labels (root.val, g)
  src_eq edge := by
    cases edge with
    | inl edge =>
      apply Fin.ext
      change ((attachLabelled H labels (root.val, g)).edges.get
        (labelledEdgeEquiv H labels _ (.inl edge))).1 = _
      rw [attachLabelled_get_old]
      rfl
    | inr edge =>
      apply Fin.ext
      change ((attachLabelled H labels (root.val, g)).edges.get
        (labelledEdgeEquiv H labels _ (.inr edge))).1 = _
      rw [attachLabelled_get_new]
      exact endpoint_equiv g root (H.src edge)
  dst_eq edge := by
    cases edge with
    | inl edge =>
      apply Fin.ext
      change ((attachLabelled H labels (root.val, g)).edges.get
        (labelledEdgeEquiv H labels _ (.inl edge))).2.1 = _
      rw [attachLabelled_get_old]
      rfl
    | inr edge =>
      apply Fin.ext
      change ((attachLabelled H labels (root.val, g)).edges.get
        (labelledEdgeEquiv H labels _ (.inr edge))).2.1 = _
      rw [attachLabelled_get_new]
      exact endpoint_equiv g root (H.dst edge)

/-- The edge labels do not affect planar rooted attachment. -/
theorem attachLabelled_planarValid {n m bt ut : ℕ}
    (H : RootedGraph (Fin n) (Fin m)) (hH : H.Planar)
    (labels : Fin m → Fin bt) (g : MixedCode)
    (hg : g.PlanarValid bt ut) (root : Fin g.vertices) :
    (attachLabelled H labels (root.val, g)).PlanarValid bt ut := by
  rw [MixedCode.planarValid_iff _
    (attachLabelled_valid H labels _ hg.1 root.isLt)]
  apply (attachLabelledIncidenceEquiv H labels g hg.1 root).planar_iff.mp
  exact ((MixedCode.planarValid_iff g hg.1).mp hg).attachRooted hH root

/-- The edge labels do not affect Eulerian degree at the root or private
vertices. -/
theorem attachLabelled_evenDegree {n m bt ut : ℕ}
    (H : RootedGraph (Fin n) (Fin m))
    (labels : Fin m → Fin bt) (g : MixedCode)
    (hg : g.Valid bt ut) (root : Fin g.vertices)
    (heven : EvenDegree g)
    (hH : ∀ vertex : PUnit ⊕ Fin n, Even (H.degree vertex)) :
    EvenDegree (attachLabelled H labels (root.val, g)) := by
  let target := attachLabelled H labels (root.val, g)
  have hvalid := attachLabelled_valid H labels (root.val, g)
    hg root.isLt
  intro vertex
  rw [GraphDegreeMachines.degree_toMultiGraph target hvalid vertex]
  let equiv := attachLabelledIncidenceEquiv H labels g hg root
  have hv := PlanarHom.MultiGraph.attachRooted_evenDegree
    (g.toMultiGraph hg) H root
    (by
      intro old
      rw [← GraphDegreeMachines.degree_toMultiGraph g hg old]
      exact heven old) hH (equiv.vertex.symm vertex)
  have heq := equiv.degree_eq (equiv.vertex.symm vertex)
  rw [← heq] at hv
  simpa only [Equiv.apply_symm_apply] using hv

end PlanarHom.RootedCodeMachines
