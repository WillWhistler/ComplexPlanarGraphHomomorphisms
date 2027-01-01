module

public import SymPlGH.Problem.Placed.PlacedUnaryPalette

/-!
# Substitute the original unaries at every vertex of an open input

Each old vertex receives an actual rooted realization of its whole
mark word. Its original incidence occurrences and exposed position
are retained. The attached root word accounts for the new degrees.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.PlacedUnaryPalette.OpenInput

open PlanarCounting.Statement (toPlanarHomGraph)
open SymPlGH (OrderedPortDrawing)
open PlanarHom PlanarHom.MultiGraph
open SymPlGH.TwoSorted.TwinPhaseCompletionData (boundaryVertexDegree)
open scoped Classical BigOperators

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  (A : PlacedUnaryPalette R) {word : Fin n → Bool}
  (H : ResidueBoundaryGadget A.residuePalette word)

/-- The vertices of the open input. -/
abbrev Host := ShoreVertices H.input.graph.val

/-- The original unary that pays the complete word of this site. -/
def piece (v : Host A H) : ResidueBoundaryGadget R (fun _ : Fin 1 => shoreSide v) :=
  match v with
  | .inl i => (A.leftWordPlacement (H.input.leftMarks i)).gadget
  | .inr i => (A.rightWordPlacement (H.input.rightMarks i)).gadget

/-- The private vertices of the unary piece substituted at a host vertex. -/
abbrev Private (v : Host A H) := (piece A H v).OneRootPrivate
/-- The edges of the unary piece substituted at a host vertex. -/
abbrev PieceEdge (v : Host A H) := Fin (piece A H v).input.graph.val.edges.length
/-- The vertices of the substituted graph: host vertices and the private vertices of the pieces. -/
abbrev Vertex := Host A H ⊕ Sigma (Private A H)
/-- The edges of the substituted graph: host edges and the edges of the pieces. -/
abbrev Edge := Fin H.input.graph.val.edges.length ⊕ Sigma (PieceEdge A H)

/-- The host graph of the open input as a multigraph. -/
abbrev oldGraph := toPlanarHomGraph (H.input.graph.val.toGraph (Classical.choose H.input.graph.property))

/-- The graph obtained by attaching the one-root unary piece at every host vertex. -/
def graph : MultiGraph (Vertex A H) (Edge A H) :=
  (oldGraph A H).attachFamily id (fun v => (piece A H v).oneRootGraph)

/-- The shore of a vertex of the substituted graph. -/
def side : Vertex A H → Bool :=
  Sum.elim shoreSide (fun v => shoreSide v.2.val)

theorem side_on_piece (v : Host A H) (x : PUnit ⊕ Private A H v) :
    side A H (attachFamilyVertex id v x) =
      shoreSide ((piece A H v).oneRootIncidence.vertex.symm x) := by
  rcases x with _ | _
  · exact ((piece A H v).typed 0).symm
  · rfl

/-- The substituted graph as a shore occurrence graph. -/
def occurrence : ShoreOccurrenceGraph (Vertex A H) (Edge A H) where
  graph := graph A H
  side := side A H
  sourceLeft := by
    rintro (e | ⟨v,e⟩)
    · rfl
    · change side A H (attachFamilyVertex id v ((piece A H v).oneRootGraph.src e)) = false
      rw [side_on_piece]
      exact congrArg shoreSide (((piece A H v).oneRootIncidence.symm.src_eq e).symm)
  targetRight := by
    rintro (e | ⟨v,e⟩)
    · rfl
    · change side A H (attachFamilyVertex id v ((piece A H v).oneRootGraph.dst e)) = true
      rw [side_on_piece]
      exact congrArg shoreSide (((piece A H v).oneRootIncidence.symm.dst_eq e).symm)

/-- The ports of the substituted graph, the host ports. -/
def ports : Fin n ↪ Vertex A H :=
  OrderedPortDrawing.renamedPorts H.ports Sum.inl Sum.inl_injective

/-- The open graph of a placed unary product has an ordered port drawing. -/
theorem exists_drawing : Nonempty (OrderedPortDrawing (graph A H) (ports A H)) := by
  obtain ⟨d,upper,edges,axis,ordered⟩ := H.ordered
  let base : OrderedPortDrawing (oldGraph A H) H.ports := ⟨d,upper,edges,axis,ordered⟩
  exact base.nonempty_attachFamily id (fun v => (piece A H v).oneRootGraph)
    (fun v => (piece A H v).oneRootGraph_ordered)

/-- The left unary rows of the substituted graph, given by the root words of the pieces. -/
def leftRows : Vertex A H → List (Fin P.leftFields.length)
  | .inl (.inl i) => (piece A H (.inl i)).unaryRootWord
  | .inl (.inr _) => []
  | .inr ⟨v,x⟩ => Sum.elim (piece A H v).input.leftMarks (fun _ => []) x.val

/-- The right unary rows of the substituted graph, given by the root words of the pieces. -/
def rightRows : Vertex A H → List (Fin P.rightFields.length)
  | .inl (.inl _) => []
  | .inl (.inr i) => (piece A H (.inr i)).unaryRootWord
  | .inr ⟨v,x⟩ => Sum.elim (fun _ => []) (piece A H v).input.rightMarks x.val

/-- The degree of a host vertex in the open graph is its degree in the host plus the root degree of
    the attached piece. -/
theorem old_degree (v : Host A H) :
    (graph A H).degree (.inl v) =
      boundaryVertexDegree H.input.graph.val v +
      boundaryVertexDegree (piece A H v).input.graph.val ((piece A H v).ports 0) := by
  unfold graph
  have placed : (∑ i : Host A H,
      if id i = v then (piece A H i).oneRootGraph.degree (.inl PUnit.unit) else 0) =
      (piece A H v).oneRootGraph.degree (.inl PUnit.unit) := by
    rw [Finset.sum_eq_single v]
    · exact ite_eq_left rfl
    · intro x _ ne
      exact ite_eq_right ne
    · intro off
      exact (off (Finset.mem_univ _)).elim
  have attached := attachFamily_degree_old (oldGraph A H) id (fun v => (piece A H v).oneRootGraph) v
  have base : (oldGraph A H).degree v = boundaryVertexDegree H.input.graph.val v := by
    cases v with
    | inl i => exact (H.input.graph.val.leftDegree_eq_multigraphDegree (Classical.choose H.input.graph.property) i).symm
    | inr i => exact (H.input.graph.val.rightDegree_eq_multigraphDegree (Classical.choose H.input.graph.property) i).symm
  have chart : (∑ i : Host A H, @ite ℕ (id i = v) (Classical.propDecidable _)
      ((piece A H i).oneRootGraph.degree (.inl PUnit.unit)) 0) =
      (∑ i : Host A H, if id i = v then (piece A H i).oneRootGraph.degree (.inl PUnit.unit) else 0) := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases eq : id i = v <;> simp only [eq, ite_true, ite_false]
  have atRoot : _ = boundaryVertexDegree (piece A H v).input.graph.val ((piece A H v).ports 0) :=
    (piece A H v).oneRootGraph_degree (.inl PUnit.unit)
  exact attached.trans (congrArg₂ (· + ·) base (chart.trans (placed.trans atRoot)))

/-- Private vertices keep their piece degrees. -/
theorem private_degree (v : Host A H) (x : Private A H v) :
    (graph A H).degree (.inr ⟨v,x⟩) =
      boundaryVertexDegree (piece A H v).input.graph.val x.val :=
  (attachFamily_degree_new (oldGraph A H) id (fun v => (piece A H v).oneRootGraph) v x).trans
    ((piece A H v).oneRootGraph_degree (.inr x))

/-- Replacing a word at an old left vertex preserves the degree
minus field grade, even when that vertex is an exposed terminal. -/
theorem old_left_current (i : Fin H.input.graph.val.leftVertices) :
    ((graph A H).degree (.inl (.inl i)) : ZMod R.leftOrder) -
      ((leftRows A H (.inl (.inl i))).map R.left_grade).sum =
    (H.input.graph.val.leftDegree i : ZMod R.leftOrder) -
      ((H.input.leftMarks i).map A.residuePalette.left_grade).sum := by
  rw [old_degree,Nat.cast_add]
  have paid := (A.leftWordPlacement (H.input.leftMarks i)).compensated
  change -((boundaryVertexDegree (piece A H (.inl i)).input.graph.val ((piece A H (.inl i)).ports 0) :
    ZMod R.leftOrder) - ((leftRows A H (.inl (.inl i))).map R.left_grade).sum) =
      ((H.input.leftMarks i).map A.residuePalette.left_grade).sum at paid
  change ((H.input.graph.val.leftDegree i : ZMod R.leftOrder) + _) - _ = _
  rw [← paid]
  abel

/-- The same compensated current equality holds on the right. -/
theorem old_right_current (i : Fin H.input.graph.val.rightVertices) :
    ((graph A H).degree (.inl (.inr i)) : ZMod R.rightOrder) -
      ((rightRows A H (.inl (.inr i))).map R.right_grade).sum =
    (H.input.graph.val.rightDegree i : ZMod R.rightOrder) -
      ((H.input.rightMarks i).map A.residuePalette.right_grade).sum := by
  rw [old_degree,Nat.cast_add]
  have paid := (A.rightWordPlacement (H.input.rightMarks i)).compensated
  change -((boundaryVertexDegree (piece A H (.inr i)).input.graph.val ((piece A H (.inr i)).ports 0) :
    ZMod R.rightOrder) - ((rightRows A H (.inl (.inr i))).map R.right_grade).sum) =
      ((H.input.rightMarks i).map A.residuePalette.right_grade).sum at paid
  change ((H.input.graph.val.rightDegree i : ZMod R.rightOrder) + _) - _ = _
  rw [← paid]
  abel

theorem left_legal (v : Vertex A H) (typed : side A H v = false)
    (off : v ∉ Set.range (ports A H)) :
    ((leftRows A H v).map R.left_grade).sum % R.leftOrder = (graph A H).degree v % R.leftOrder := by
  rcases v with (i | i) | ⟨root,x⟩
  · have old : Sum.inl i ∉ Set.range H.ports := by
      rintro ⟨j,eq⟩
      exact off ⟨j,congrArg Sum.inl eq⟩
    have current : (H.input.graph.val.leftDegree i : ZMod R.leftOrder) =
        ((H.input.leftMarks i).map A.residuePalette.left_grade).sum :=
      ((ZMod.natCast_eq_natCast_iff _ _ _).mpr (H.legal.1 i old)).symm
    have known := old_left_current A H i
    rw [current,sub_self] at known
    exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp (sub_eq_zero.mp known)).symm
  · cases typed
  · rw [private_degree]
    have old := (piece A H root).oneRootPrivate_offBoundary x
    cases site : x.val with
    | inl i =>
      rw [site] at old
      have rows : leftRows A H (.inr ⟨root,x⟩) = (piece A H root).input.leftMarks i := by
        exact congrArg (Sum.elim (piece A H root).input.leftMarks (fun _ => [])) site
      rw [rows]
      exact (piece A H root).legal.1 i old
    | inr i =>
      change shoreSide x.val = false at typed
      rw [site] at typed
      cases typed

theorem right_legal (v : Vertex A H) (typed : side A H v = true)
    (off : v ∉ Set.range (ports A H)) :
    ((rightRows A H v).map R.right_grade).sum % R.rightOrder = (graph A H).degree v % R.rightOrder := by
  rcases v with (i | i) | ⟨root,x⟩
  · cases typed
  · have old : Sum.inr i ∉ Set.range H.ports := by
      rintro ⟨j,eq⟩
      exact off ⟨j,congrArg Sum.inl eq⟩
    have current : (H.input.graph.val.rightDegree i : ZMod R.rightOrder) =
        ((H.input.rightMarks i).map A.residuePalette.right_grade).sum :=
      ((ZMod.natCast_eq_natCast_iff _ _ _).mpr (H.legal.2 i old)).symm
    have known := old_right_current A H i
    rw [current,sub_self] at known
    exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp (sub_eq_zero.mp known)).symm
  · rw [private_degree]
    have old := (piece A H root).oneRootPrivate_offBoundary x
    cases site : x.val with
    | inl i =>
      change shoreSide x.val = true at typed
      rw [site] at typed
      cases typed
    | inr i =>
      rw [site] at old
      have rows : rightRows A H (.inr ⟨root,x⟩) = (piece A H root).input.rightMarks i := by
        exact congrArg (Sum.elim (fun _ => []) (piece A H root).input.rightMarks) site
      rw [rows]
      exact (piece A H root).legal.2 i old

set_option backward.isDefEq.respectTransparency false in
/-- The resulting ordered graph is an actual old-palette gadget.
Only its original host vertices can retain a boundary current. -/
def assemble : ResidueBoundaryGadget R word := by
  let G := occurrence A H
  let D := Classical.choice (exists_drawing A H)
  let pinned := G.portNumber (ports A H)
  let input : FieldedInput P := ⟨G.planeInput D.drawing,
    fun i => leftRows A H (G.vertexNumber.symm (.inl i)),
    fun i => rightRows A H (G.vertexNumber.symm (.inr i))⟩
  refine ⟨input,pinned,fun i => (G.vertexNumber_side (ports A H i)).trans (H.typed i),
    G.planeInput_ordered D,?_⟩
  have privateSite (v : Vertex A H) (off : G.vertexNumber v ∉ Set.range pinned) :
      v ∉ Set.range (ports A H) := by
    rintro ⟨i,read⟩
    exact off ⟨i,congrArg G.vertexNumber read⟩
  constructor
  · intro i off
    let v := G.vertexNumber.symm (Sum.inl i)
    have number : G.vertexNumber v = .inl i := G.vertexNumber.apply_symm_apply _
    have site := G.vertexNumber_side v
    have degree := G.vertexDegree_numbered v
    rw [number] at site degree
    change input.graph.val.leftDegree i = (graph A H).degree v at degree
    change ((leftRows A H v).map R.left_grade).sum % R.leftOrder = input.graph.val.leftDegree i % R.leftOrder
    rw [degree]
    exact left_legal A H v site.symm (privateSite v (number ▸ off))
  · intro i off
    let v := G.vertexNumber.symm (Sum.inr i)
    have number : G.vertexNumber v = .inr i := G.vertexNumber.apply_symm_apply _
    have site := G.vertexNumber_side v
    have degree := G.vertexDegree_numbered v
    rw [number] at site degree
    change input.graph.val.rightDegree i = (graph A H).degree v at degree
    change ((rightRows A H v).map R.right_grade).sum % R.rightOrder = input.graph.val.rightDegree i % R.rightOrder
    rw [degree]
    exact right_legal A H v site.symm (privateSite v (number ▸ off))

/-- At a left terminal the original and substituted gadgets have
identical compensated current in the physically incident shore. -/
theorem assemble_leftPortCurrent {i : Fin n} {v : Fin H.input.graph.val.leftVertices}
    (atPort : H.ports i = .inl v) : ((assemble A H).portCurrent i).1 = (H.portCurrent i).1 := by
  let G := occurrence A H
  let V : Vertex A H := .inl (.inl v)
  have port : (assemble A H).ports i = G.vertexNumber V :=
    congrArg (fun x => G.vertexNumber (.inl x)) atPort
  have tag : shoreSide (G.vertexNumber V) = false := G.vertexNumber_side V
  cases number : G.vertexNumber V with
  | inr j =>
    rw [number] at tag
    cases tag
  | inl j =>
    have here : (assemble A H).ports i = .inl j := port.trans number
    have row : (assemble A H).input.leftMarks j = leftRows A H V :=
      congrArg (leftRows A H) (G.vertexNumber.symm_apply_eq.mpr number.symm)
    have degree : (assemble A H).input.graph.val.leftDegree j = (graph A H).degree V :=
      (congrArg (boundaryVertexDegree G.code) number.symm).trans (G.vertexDegree_numbered V)
    unfold ResidueBoundaryGadget.portCurrent ResiduePalette.vertexCurrent
    rw [here,atPort]
    change ((assemble A H).input.graph.val.leftDegree j : ZMod R.leftOrder) -
        (((assemble A H).input.leftMarks j).map R.left_grade).sum =
      (H.input.graph.val.leftDegree v : ZMod R.leftOrder) -
        ((H.input.leftMarks v).map A.residuePalette.left_grade).sum
    rw [row,degree]
    exact old_left_current A H v

/-- The right terminal retains its physically incident shore current. -/
theorem assemble_rightPortCurrent {i : Fin n} {v : Fin H.input.graph.val.rightVertices}
    (atPort : H.ports i = .inr v) : ((assemble A H).portCurrent i).2 = (H.portCurrent i).2 := by
  let G := occurrence A H
  let V : Vertex A H := .inl (.inr v)
  have port : (assemble A H).ports i = G.vertexNumber V :=
    congrArg (fun x => G.vertexNumber (.inl x)) atPort
  have tag : shoreSide (G.vertexNumber V) = true := G.vertexNumber_side V
  cases number : G.vertexNumber V with
  | inl j =>
    rw [number] at tag
    cases tag
  | inr j =>
    have here : (assemble A H).ports i = .inr j := port.trans number
    have row : (assemble A H).input.rightMarks j = rightRows A H V :=
      congrArg (rightRows A H) (G.vertexNumber.symm_apply_eq.mpr number.symm)
    have degree : (assemble A H).input.graph.val.rightDegree j = (graph A H).degree V :=
      (congrArg (boundaryVertexDegree G.code) number.symm).trans (G.vertexDegree_numbered V)
    unfold ResidueBoundaryGadget.portCurrent ResiduePalette.vertexCurrent
    rw [here,atPort]
    change ((assemble A H).input.graph.val.rightDegree j : ZMod R.rightOrder) -
        (((assemble A H).input.rightMarks j).map R.right_grade).sum =
      (H.input.graph.val.rightDegree v : ZMod R.rightOrder) -
        ((H.input.rightMarks v).map A.residuePalette.right_grade).sum
    rw [row,degree]
    exact old_right_current A H v

end SymPlGH.TwoSorted.PlacedUnaryPalette.OpenInput
