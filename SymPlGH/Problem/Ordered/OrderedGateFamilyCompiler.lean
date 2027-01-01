module

public import SymPlGH.Problem.Ordered.OrderedGateFamilySpokeCollapse
public import SymPlGH.Problem.Ordered.OrderedGateFamilyLayout

/-!
# Planarity of the literal gate compiler with a family of drawn templates

Every template of the list carries an ordered boundary drawing. Each gate has
its own template, its original port list and a measured order at its
incidence vertex. The compiler's vertex and edge indices agree with the graph
obtained by inserting all disks and contracting the connecting trees.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.OrderedGateFamily

open PlanarHom PlanarHom.MultiGraph PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FixedGadgetNetwork SymPlGH.FlattenBlocks
open PlanarHom.CirclePoleChart PlanarHom.RadialPottsAssemblyGeometry
open scoped Classical

/-- A template with numbered private vertices and edges, an ordered boundary
drawing and one palette index per edge. -/
structure DrawnTemplate (b n : ℕ) where
  privateCount : ℕ
  edgeCount : ℕ
  graph : MultiGraph (Fin n ⊕ Fin privateCount) (Fin edgeCount)
  drawing : OrderedBoundaryDrawing graph
  label : Fin edgeCount → Fin b

namespace DrawnTemplate

variable {b n : ℕ}

/-- The numbered template of a drawn template. -/
def template (T : DrawnTemplate b n) : Template := ofColoredFinGraph T.graph T.label

/-- The template of a drawn template has `n` boundary vertices. -/
@[simp] theorem template_boundary (T : DrawnTemplate b n) : T.template.boundary = n := rfl

/-- The template has the private count of the drawn gate. -/
@[simp] theorem template_privateCount (T : DrawnTemplate b n) :
    T.template.privateCount = T.privateCount := rfl

/-- The template has the edge count of the drawn gate. -/
@[simp] theorem template_edges_length (T : DrawnTemplate b n) :
    T.template.edges.length = T.edgeCount := by
  simp [template, ofColoredFinGraph]

/-- The code of each drawn template is valid. -/
theorem valid (T : DrawnTemplate b n) : T.template.code.Valid b 0 :=
  ofColoredFinGraph_valid T.graph T.label

/-- Each template edge is the numbered edge of the drawn gate. -/
theorem template_edge (T : DrawnTemplate b n) (j : Fin T.edgeCount) (h : j.val < T.template.edges.length) :
    T.template.edges[j.val] = ((finSumFinEquiv (T.graph.src j)).val,
      (finSumFinEquiv (T.graph.dst j)).val, (T.label j).val) := by
  simp [template, ofColoredFinGraph]

/-- Remapping a template vertex sends boundary vertex `i` to the `i`-th port and private vertex `p`
    to `offset + p`. -/
theorem remapVertex_finSum (T : DrawnTemplate b n) (offset : ℕ) (ports : List ℕ)
    (x : Fin n ⊕ Fin T.privateCount) :
    remapVertex T.template offset ports (finSumFinEquiv x).val =
      Sum.elim (fun i : Fin n => ports.getD i.val 0) (fun p => offset + p.val) x := by
  rcases x with i | p
  · simp [remapVertex, i.isLt]
  · simp [remapVertex]

end DrawnTemplate

variable {b m : ℕ} (T : Fin m → Σ n, DrawnTemplate b n)

/-- The template list of a family of drawn templates. -/
def templates : List Template := List.ofFn fun i => (T i).2.template

/-- Every template of a drawn template family has a valid code with no ternary labels. -/
theorem templates_valid : ∀ t ∈ templates T, t.code.Valid b 0 := by
  intro t ht
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
  exact (T i).2.valid

variable (w : Network) (valid : w.Valid (templates T) b 0)

include valid in
/-- Every gate label is below the number of templates. -/
theorem gate_label_lt (g : Fin w.gates.length) : w.gates[g].1 < m := by
  have h := (valid.2.2 _ (List.getElem_mem g.isLt)).1
  simpa [templates] using h

/-- The drawn template of a gate. -/
def gateIndex (g : Fin w.gates.length) : Fin m := ⟨w.gates[g].1, gate_label_lt T w valid g⟩

/-- The arity of a gate. -/
abbrev arity (g : Fin w.gates.length) : ℕ := (T (gateIndex T w valid g)).1

/-- The template of gate `g` is the template of its drawn family member. -/
theorem gateTemplate_eq (g : Fin w.gates.length) :
    gateTemplate (templates T) w.gates[g] = (T (gateIndex T w valid g)).2.template := by
  unfold gateTemplate templates
  rw [List.getD_eq_getElem _ _ (by simpa using gate_label_lt T w valid g), List.getElem_ofFn]
  rfl

/-- Each gate has as many ports as its arity. -/
theorem ports_length (g : Fin w.gates.length) : w.gates[g].2.length = arity T w valid g := by
  have h : w.gates[g].2.length = (gateTemplate (templates T) w.gates[g]).boundary :=
    (valid.2.2 _ (List.getElem_mem g.isLt)).2.1
  rw [h, gateTemplate_eq T w valid g]
  rfl

/-- The base vertex at each printed port of a gate. -/
def printedPorts (g : Fin w.gates.length) (i : Fin (arity T w valid g)) : Fin w.base.vertices :=
  ⟨w.gates[g].2.getD i.val 0, by
    have h := valid.2.2 _ (List.getElem_mem g.isLt)
    have fits : i.val < w.gates[g].2.length := (ports_length T w valid g).symm ▸ i.isLt
    apply h.2.2
    rw [List.getD_eq_getElem _ _ fits]
    exact List.getElem_mem fits⟩

/-- The plane incidence graph with a separate uncoloured centre for each gate. -/
def printedIncidence : MultiGraph (Fin w.base.vertices ⊕ Fin w.gates.length)
    (Incidence (Fin w.base.edges.length) (Fin w.gates.length) (arity T w valid)) :=
  incidenceGraph (w.base.toMultiGraph valid.1).src (w.base.toMultiGraph valid.1).dst
    (printedPorts T w valid)

include valid in
/-- The compiled gate family is valid. -/
theorem compiled_valid : (compile (templates T) w).Valid b 0 :=
  compile_valid (templates T) (templates_valid T) w.base w.gates valid.1 le_rfl valid.2.2

/-- The inner graph of a gate. -/
def innerGraph (g : Fin w.gates.length) :
    MultiGraph (Fin (arity T w valid g) ⊕ Fin (T (gateIndex T w valid g)).2.privateCount)
      (Fin (T (gateIndex T w valid g)).2.edgeCount) :=
  (T (gateIndex T w valid g)).2.graph

/-- The graph obtained by attaching every gate's template at its printed ports. -/
def attached : MultiGraph (Fin w.base.vertices ⊕ Σ g, Fin (T (gateIndex T w valid g)).2.privateCount)
    (Fin w.base.edges.length ⊕ Σ g, Fin (T (gateIndex T w valid g)).2.edgeCount) :=
  attachedGraph (w.base.toMultiGraph valid.1).src (w.base.toMultiGraph valid.1).dst
    (printedPorts T w valid) (innerGraph T w valid)

/-- The private width of a gate is the private count of its template. -/
theorem privateWidth_eq (g : Fin w.gates.length) :
    privateWidth (templates T) w.gates g = (T (gateIndex T w valid g)).2.privateCount := by
  unfold privateWidth
  rw [gateTemplate_eq T w valid g]
  rfl

/-- The number of edges contributed by gate `g` is the edge count of its template. -/
theorem gateEdges_length (g : Fin w.gates.length) :
    (gateEdges (templates T) w.base.vertices w.gates g).length = (T (gateIndex T w valid g)).2.edgeCount := by
  unfold gateEdges
  rw [List.length_map, gateTemplate_eq T w valid g]
  simp

/-- Vertices of the attached graph are the vertices of the compiled code. -/
def attachedVertexEquiv :
    (Fin w.base.vertices ⊕ Σ g, Fin (T (gateIndex T w valid g)).2.privateCount) ≃
      Fin (compile (templates T) w).vertices :=
  ((Equiv.refl _).sumCongr (Equiv.sigmaCongrRight fun g => finCongr (privateWidth_eq T w valid g).symm)).trans
    (vertexNumber (templates T) w.base w.gates)

/-- Edges of the attached graph are the edges of the compiled code. -/
def attachedEdgeEquiv :
    (Fin w.base.edges.length ⊕ Σ g, Fin (T (gateIndex T w valid g)).2.edgeCount) ≃
      Fin (compile (templates T) w).edges.length :=
  ((Equiv.refl _).sumCongr (Equiv.sigmaCongrRight fun g => finCongr (gateEdges_length T w valid g).symm)).trans
    (edgeNumber (templates T) w.base w.gates)

/-- A base vertex keeps its number after gate attachment. -/
theorem attachedVertexEquiv_base (v : Fin w.base.vertices) :
    (attachedVertexEquiv T w valid (.inl v)).val = v.val := rfl

/-- Private gate vertices are numbered after the base and earlier gates. -/
theorem attachedVertexEquiv_gate (g : Fin w.gates.length) (p : Fin (T (gateIndex T w valid g)).2.privateCount) :
    (attachedVertexEquiv T w valid (.inr ⟨g, p⟩)).val =
      w.base.vertices + offset (privateWidth (templates T) w.gates) g + p.val := by
  change (vertexNumber (templates T) w.base w.gates (.inr ⟨g, Fin.cast (privateWidth_eq T w valid g).symm p⟩)).val = _
  rw [vertexNumber_gate]
  rfl

/-- Remapping a template edge remaps its endpoints. -/
theorem remapEdge_read {b n : ℕ} (t : Template) (D : DrawnTemplate b n) (ht : t = D.template)
    (offset : ℕ) (ports : List ℕ) (j : Fin D.edgeCount) (k : ℕ) (hk : k < t.edges.length)
    (hkj : k = j.val) :
    remapEdge t offset ports t.edges[k] =
      (remapVertex D.template offset ports (finSumFinEquiv (D.graph.src j)).val,
        remapVertex D.template offset ports (finSumFinEquiv (D.graph.dst j)).val, (D.label j).val) := by
  subst ht hkj
  rw [D.template_edge j]
  rfl

/-- The word of a gate edge in the compiled code. -/
theorem attachedEdge_word (g : Fin w.gates.length) (j : Fin (T (gateIndex T w valid g)).2.edgeCount) :
    (compile (templates T) w).edges[(attachedEdgeEquiv T w valid (.inr ⟨g, j⟩)).val] =
      (remapVertex (T (gateIndex T w valid g)).2.template
          (w.base.vertices + offset (privateWidth (templates T) w.gates) g) w.gates[g].2
          (finSumFinEquiv ((T (gateIndex T w valid g)).2.graph.src j)).val,
        remapVertex (T (gateIndex T w valid g)).2.template
          (w.base.vertices + offset (privateWidth (templates T) w.gates) g) w.gates[g].2
          (finSumFinEquiv ((T (gateIndex T w valid g)).2.graph.dst j)).val,
        ((T (gateIndex T w valid g)).2.label j).val) := by
  change (compile (templates T) ⟨w.base, w.gates⟩).edges[(edgeNumber (templates T) w.base w.gates
    (.inr ⟨g, finCongr (gateEdges_length T w valid g).symm j⟩)).val] = _
  rw [edgeNumber_gate]
  unfold gateEdges
  rw [List.getElem_map]
  exact remapEdge_read _ _ (gateTemplate_eq T w valid g) _ _ j _ _ rfl

/-- Base edges keep their place in the compiled graph. -/
theorem attachedEdge_base_word (e : Fin w.base.edges.length) :
    (compile (templates T) w).edges[(attachedEdgeEquiv T w valid (.inl e)).val] = w.base.edges[e.val] :=
  edgeNumber_base (templates T) w.base w.gates e

/-- **The compiled code is the attached graph.** -/
def compileIncidenceEquiv :
    IncidenceEquiv (attached T w valid)
      ((compile (templates T) w).toMultiGraph (compiled_valid T w valid)) where
  vertex := attachedVertexEquiv T w valid
  edge := attachedEdgeEquiv T w valid
  src_eq e := by
    apply Fin.ext
    change ((compile (templates T) w).edges[(attachedEdgeEquiv T w valid e).val]).1 = _
    rcases e with e | ⟨g, j⟩
    · rw [attachedEdge_base_word]
      rfl
    · rw [attachedEdge_word]
      simp only [DrawnTemplate.remapVertex_finSum]
      change _ = (attachedVertexEquiv T w valid (Sum.elim (Sum.inl ∘ printedPorts T w valid g)
        (fun p => .inr ⟨g, p⟩) ((T (gateIndex T w valid g)).2.graph.src j))).val
      generalize (T (gateIndex T w valid g)).2.graph.src j = x
      rcases x with i | p
      · rfl
      · exact (attachedVertexEquiv_gate T w valid g p).symm
  dst_eq e := by
    apply Fin.ext
    change ((compile (templates T) w).edges[(attachedEdgeEquiv T w valid e).val]).2.1 = _
    rcases e with e | ⟨g, j⟩
    · rw [attachedEdge_base_word]
      rfl
    · rw [attachedEdge_word]
      simp only [DrawnTemplate.remapVertex_finSum]
      change _ = (attachedVertexEquiv T w valid (Sum.elim (Sum.inl ∘ printedPorts T w valid g)
        (fun p => .inr ⟨g, p⟩) ((T (gateIndex T w valid g)).2.graph.dst j))).val
      generalize (T (gateIndex T w valid g)).2.graph.dst j = x
      rcases x with i | p
      · rfl
      · exact (attachedVertexEquiv_gate T w valid g p).symm

/-- A measured plane witness for the printed incidence lists. Each gate's
listed ports run monotonically in one direction in its pole chart. -/
structure HostDrawing where
  drawing : PlaneDrawing (printedIncidence T w valid)
  radius : ℝ
  positive : 0 < radius
  small : ∀ v p, p ∈ drawing.forbidden v → 4 * radius < dist p (drawing.point v)
  cut : drawing.Trimming radius
  pole : Fin w.gates.length → Plane
  unit : ∀ g, rayLength (pole g) = 1
  avoids : ∀ g i, cut.squarePortDirection (.inr g) (gatePortOrder cut g i) ≠ pole g
  ordered : ∀ g,
    let row (i : Fin (arity T w valid g)) :=
      height (pole g) (cut.squarePortDirection (.inr g) (gatePortOrder cut g i))
    StrictMono row ∨ StrictAnti row

/-- **The measured incidence witness gives planarity of the compiled code.** -/
theorem attached_planar (D : HostDrawing T w valid) : (attached T w valid).Planar :=
  attachedGraph_planar_of_expansion D.cut (innerGraph T w valid)
    (expandedGraph_planar_either D.cut (innerGraph T w valid)
      (fun g => (T (gateIndex T w valid g)).2.drawing) D.positive D.small D.pole D.unit D.avoids D.ordered)

/-- A host drawing makes the compiled gate family planar. -/
theorem compile_planar (D : HostDrawing T w valid) :
    ((compile (templates T) w).toMultiGraph (compiled_valid T w valid)).Planar :=
  (compileIncidenceEquiv T w valid).planar_iff.mp (attached_planar T w valid D)

/-- Compiling a gate word with a host drawing gives a plane valid code. -/
theorem compile_planarValid (D : HostDrawing T w valid) :
    (compile (templates T) w).PlanarValid b 0 :=
  (planarValid_iff _ (compiled_valid T w valid)).mpr (compile_planar T w valid D)

end SymPlGH.OrderedGateFamily
