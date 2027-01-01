module

public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedPendantBoundary
public import SymPlGH.Problem.TwoSorted.TwoSortedRootedBoundaryRead
public import SymPlGH.Problem.Rooted.RootedFamilyDegree

/-!
# The actual occurrence graph for private framed attachments

The construction keeps the host edge occurrences and appends the
specified finite copies at their original root sites. The original
terminals retain their rows, degrees and order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FramedPendantPlacement

open PlanarCounting.Statement (toPlanarHomGraph)
open PlanarHom PlanarHom.MultiGraph
open SymPlGH.TwoSorted.TwinPhaseCompletionData (boundaryVertexDegree)
open scoped Classical

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {word : Fin n → Bool} {D : FramedProductData P R}
  {L : LeftFramedPendantShift D} {T : RightFramedPendantShift D}
  {H : ResidueBoundaryGadget D.residuePalette word} (C : FramedPendantPlacement L T H)

/-- The vertices of the host graph. -/
abbrev HostVertex := ShoreVertices H.input.graph.val

/-- The number of rooted copies at a numbered host vertex. -/
def copyCount : HostVertex (H := H) → ℕ :=
  Sum.elim (fun v => (C.leftCopies v).val) (fun v => (C.rightCopies v).val)

/-- The pendant gadget attached at a host vertex. -/
def sitePiece (_ : FramedPendantPlacement L T H) (v : HostVertex (H := H)) :
    ResidueBoundaryGadget R (fun _ : Fin 1 => shoreSide v) := by
  cases v
  · exact L.pendant
  · exact T.pendant

/-- The attachment sites: a host vertex and one of its copies. -/
abbrev CopySite := Σ v : HostVertex (H := H), Fin (C.copyCount v)

/-- The private vertices of the pendant at a site. -/
abbrev Private (i : C.CopySite) := (C.sitePiece i.1).OneRootPrivate

/-- The edges of the pendant at a site. -/
abbrev CopyEdge (i : C.CopySite) := Fin (C.sitePiece i.1).input.graph.val.edges.length

/-- The vertices of the attached graph: host vertices and pendant private vertices. -/
abbrev Vertex := HostVertex (H := H) ⊕ Sigma C.Private

/-- The edges of the attached graph: host edges and pendant edges. -/
abbrev Edge := Fin H.input.graph.val.edges.length ⊕ Sigma C.CopyEdge

/-- The host graph as a multigraph. -/
abbrev oldGraph (_ : FramedPendantPlacement L T H) :=
  toPlanarHomGraph (H.input.graph.val.toGraph (Classical.choose H.input.graph.property))

/-- The host graph with a pendant attached at every copy site. -/
def graph : MultiGraph C.Vertex C.Edge :=
  C.oldGraph.attachFamily Sigma.fst (fun i => (C.sitePiece i.1).oneRootGraph)

/-- The shore of a vertex of the attached graph. -/
def side : C.Vertex → Bool :=
  Sum.elim shoreSide (fun v => shoreSide v.2.val)

theorem side_attachFamilyVertex (i : C.CopySite) (v : PUnit ⊕ C.Private i) :
    C.side (attachFamilyVertex Sigma.fst i v) =
      shoreSide ((C.sitePiece i.1).oneRootIncidence.vertex.symm v) := by
  rcases v with u | w
  · cases u
    exact ((C.sitePiece i.1).typed 0).symm
  · rfl

/-- The attached graph as a shore occurrence graph. -/
def occurrenceGraph : ShoreOccurrenceGraph C.Vertex C.Edge where
  graph := C.graph
  side := C.side
  sourceLeft := by
    rintro (e | ⟨i,e⟩)
    · rfl
    · change C.side (attachFamilyVertex Sigma.fst i ((C.sitePiece i.1).oneRootGraph.src e)) = false
      rw [C.side_attachFamilyVertex]
      exact congrArg shoreSide (((C.sitePiece i.1).oneRootIncidence.symm.src_eq e).symm)
  targetRight := by
    rintro (e | ⟨i,e⟩)
    · rfl
    · change C.side (attachFamilyVertex Sigma.fst i ((C.sitePiece i.1).oneRootGraph.dst e)) = true
      rw [C.side_attachFamilyVertex]
      exact congrArg shoreSide (((C.sitePiece i.1).oneRootIncidence.symm.dst_eq e).symm)

/-- The ports of the attached graph, the host ports. -/
def attachedPorts : Fin n ↪ C.Vertex :=
  OrderedPortDrawing.renamedPorts H.ports Sum.inl Sum.inl_injective

/-- Each attached port lies on the shore given by the word. -/
theorem attachedPorts_typed (i : Fin n) : C.side (C.attachedPorts i) = word i := H.typed i

/-- The pendant graph has an ordered port drawing. -/
theorem exists_orderedDrawing : Nonempty (OrderedPortDrawing C.graph C.attachedPorts) := by
  obtain ⟨d,nonnegative,curves,axis,order⟩ := H.ordered
  let original : OrderedPortDrawing C.oldGraph H.ports := ⟨d,nonnegative,curves,axis,order⟩
  exact original.nonempty_attachFamily Sigma.fst (fun i : C.CopySite => (C.sitePiece i.1).oneRootGraph)
    (fun i => (C.sitePiece i.1).oneRootGraph_ordered)

/-- The left marks at a vertex of the attached graph. -/
def leftRows : C.Vertex → List (Fin P.leftFields.length) :=
  Sum.elim (Sum.elim C.leftMarks (fun _ => [])) fun place =>
    Sum.elim (C.sitePiece place.1.1).input.leftMarks (fun _ => []) place.2.val

/-- The right marks at a vertex of the attached graph. -/
def rightRows : C.Vertex → List (Fin P.rightFields.length) :=
  Sum.elim (Sum.elim (fun _ => []) C.rightMarks) fun place =>
    Sum.elim (fun _ => []) (C.sitePiece place.1.1).input.rightMarks place.2.val

/-- Private attached vertices keep their piece degrees. -/
theorem attached_private_degree (i : C.CopySite) (v : C.Private i) :
    C.graph.degree (.inr ⟨i,v⟩) =
      boundaryVertexDegree (C.sitePiece i.1).input.graph.val v.val :=
  (attachFamily_degree_new C.oldGraph Sigma.fst (fun j : C.CopySite => (C.sitePiece j.1).oneRootGraph) i v).trans
    ((C.sitePiece i.1).oneRootGraph_degree (.inr v))

/-- Old vertices gain the copy count times the piece root degree. -/
theorem attached_old_degree (v : HostVertex (H := H)) :
    C.graph.degree (.inl v) =
      boundaryVertexDegree H.input.graph.val v + C.copyCount v *
        boundaryVertexDegree (C.sitePiece v).input.graph.val ((C.sitePiece v).ports 0) := by
  rw [show C.graph.degree (.inl v) = C.oldGraph.degree v +
      C.copyCount v * (C.sitePiece v).oneRootGraph.degree (.inl PUnit.unit) from
        attachCopies_degree_old C.oldGraph C.copyCount (fun v => (C.sitePiece v).oneRootGraph) v]
  rw [(C.sitePiece v).oneRootGraph_degree]
  congr 1
  cases v with
  | inl v => exact (H.input.graph.val.leftDegree_eq_multigraphDegree
      (Classical.choose H.input.graph.property) v).symm
  | inr v => exact (H.input.graph.val.rightDegree_eq_multigraphDegree
      (Classical.choose H.input.graph.property) v).symm

/-- Each attached port has its original boundary degree. -/
theorem attached_port_degree (i : Fin n) :
    C.graph.degree (C.attachedPorts i) = boundaryVertexDegree H.input.graph.val (H.ports i) := by
  change C.graph.degree (.inl (H.ports i)) = _
  rw [C.attached_old_degree]
  have noCopies : C.copyCount (H.ports i) = 0 := by
    rcases atPort : H.ports i with x | y
    · exact (C.leftBare x ⟨i,atPort⟩).2
    · exact (C.rightBare y ⟨i,atPort⟩).2
  rw [noCopies,zero_mul,add_zero]

/-- Attached ports carry no left rows. -/
theorem leftRows_at_port (i : Fin n) : C.leftRows (C.attachedPorts i) = [] := by
  change Sum.elim C.leftMarks (fun _ => []) (H.ports i) = []
  rcases atPort : H.ports i with x | y
  · exact (C.leftBare x ⟨i,atPort⟩).1
  · rfl

/-- Attached ports carry no right rows. -/
theorem rightRows_at_port (i : Fin n) : C.rightRows (C.attachedPorts i) = [] := by
  change Sum.elim (fun _ => []) C.rightMarks (H.ports i) = []
  rcases atPort : H.ports i with x | y
  · rfl
  · exact (C.rightBare y ⟨i,atPort⟩).1

private theorem private_old {v : HostVertex (H := H)} (off : Sum.inl v ∉ Set.range C.attachedPorts) :
    v ∉ Set.range H.ports := by
  rintro ⟨i,read⟩
  exact off ⟨i,congrArg Sum.inl read⟩

/-- Grades at the new left sites read the copied private incidence
or the exact degree added at the host root. -/
theorem leftRows_legal (v : C.Vertex) (left : C.side v = false)
    (off : v ∉ Set.range C.attachedPorts) :
    ((C.leftRows v).map R.left_grade).sum % R.leftOrder = C.graph.degree v % R.leftOrder := by
  rcases v with (x | y) | ⟨i,v⟩
  · rw [C.attached_old_degree]
    exact C.leftLegal x (C.private_old off)
  · cases left
  · rw [C.attached_private_degree]
    have privateVertex := (C.sitePiece i.1).oneRootPrivate_offBoundary v
    rcases read : v.val with x | y
    · rw [read] at privateVertex
      unfold leftRows
      rw [Sum.elim_inr,read]
      exact (C.sitePiece i.1).legal.1 x privateVertex
    · change shoreSide v.val = false at left
      rw [read] at left
      cases left

/-- The right sites follow the same degree accounting. -/
theorem rightRows_legal (v : C.Vertex) (right : C.side v = true)
    (off : v ∉ Set.range C.attachedPorts) :
    ((C.rightRows v).map R.right_grade).sum % R.rightOrder = C.graph.degree v % R.rightOrder := by
  rcases v with (x | y) | ⟨i,v⟩
  · cases right
  · rw [C.attached_old_degree]
    exact C.rightLegal y (C.private_old off)
  · rw [C.attached_private_degree]
    have privateVertex := (C.sitePiece i.1).oneRootPrivate_offBoundary v
    rcases read : v.val with x | y
    · change shoreSide v.val = true at right
      rw [read] at right
      cases right
    · rw [read] at privateVertex
      unfold rightRows
      rw [Sum.elim_inr,read]
      exact (C.sitePiece i.1).legal.2 y privateVertex

end SymPlGH.TwoSorted.FramedPendantPlacement
