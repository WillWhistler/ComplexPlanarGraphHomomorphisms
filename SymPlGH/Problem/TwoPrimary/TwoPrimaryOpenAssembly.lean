module

public import SymPlGH.Problem.TwoPrimary.TwoPrimaryOpenGeometry
public import SymPlGH.Problem.TwoSorted.TwoSortedNumberedOpenRead

/-!
# The actual ordered source gadget

All private rows are the original repeated mark or an empty neutral
row. Every old vertex has an empty source row. The degree identities
certify the interior and keep the boundary unrestricted.
-/

@[expose] public section

namespace SymPlGH.TwoSorted.TwoPrimaryMarkLift.Open

open PlanarHom PlanarHom.MultiGraph
open SymPlGH.TwoSorted.TwinPhaseCompletionData (boundaryVertexDegree)
open scoped Classical BigOperators

noncomputable section

variable {q m n arity : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {word : Fin arity → Bool} (D : TwoPrimaryMarkLift (m := m) (n := n) P R)
  (G : ResidueBoundaryGadget D.inducedGrading word)

/-- The left marks at a private vertex of a pendant macro. -/
def privateLeftRows : (s : Bool) → MarkedRootedMacro R s 1 2 → Private → List (Fin P.leftFields.length)
  | false, M, .inl i => M.sameMarks i
  | true, M, .inr i => M.oppositeMarks i
  | _, _, _ => []

/-- The right marks at a private vertex of a pendant macro. -/
def privateRightRows : (s : Bool) → MarkedRootedMacro R s 1 2 → Private → List (Fin P.rightFields.length)
  | true, M, .inl i => M.sameMarks i
  | false, M, .inr i => M.oppositeMarks i
  | _, _, _ => []

/-- The left marks at a vertex of the assembled graph. -/
def leftRows : Vertex D G → List (Fin P.leftFields.length)
  | .inr ⟨i,v⟩ => privateLeftRows (shoreSide i.1) (D.markedPendant (shoreSide i.1) (label D G i)) v
  | .inl _ => []

/-- The right marks at a vertex of the assembled graph. -/
def rightRows : Vertex D G → List (Fin P.rightFields.length)
  | .inr ⟨i,v⟩ => privateRightRows (shoreSide i.1) (D.markedPendant (shoreSide i.1) (label D G i)) v
  | .inl _ => []

private theorem host_off {v : Host D G} (off : Sum.inl v ∉ Set.range (ports D G)) :
    v ∉ Set.range G.ports := by
  rintro ⟨i,eq⟩
  exact off ⟨i,congrArg Sum.inl eq⟩

private theorem attached_degree (i : Site D G) (v : Private) :
    (graph D G).degree (.inr ⟨i,v⟩) = (piece D G i).degree (.inr v) :=
  attachFamily_degree_new (baseGraph D G) Sigma.fst (piece D G) i v

set_option backward.isDefEq.respectTransparency false in
/-- At a private left vertex, the total grade of its rows is its degree modulo the left order. -/
theorem leftRows_legal (v : Vertex D G) (left : side D G v = false)
    (off : v ∉ Set.range (ports D G)) :
    ((leftRows D G v).map R.left_grade).sum % R.leftOrder = (graph D G).degree v % R.leftOrder := by
  rcases v with (v | v) | ⟨⟨(v | v),j⟩,(a | a)⟩
  · rw [old_degree]
    have legal := (D.sourceWord_grade false (G.input.leftMarks v)).trans (G.legal.1 v (host_off D G off))
    exact (Nat.mod_eq_zero_of_dvd (D.sourceRoot_legal false (sourceWord D G (.inl v))
      (G.input.graph.val.leftDegree v) legal)).symm
  · cases left
  · rw [attached_degree]
    exact (D.markedPendant false (label D G ⟨.inl v,j⟩)).sameLegal a
  · cases left
  · cases left
  · rw [attached_degree]
    exact (D.markedPendant true (label D G ⟨.inr v,j⟩)).oppositeLegal a

set_option backward.isDefEq.respectTransparency false in
/-- At a private right vertex, the total grade of its rows is its degree modulo the right order. -/
theorem rightRows_legal (v : Vertex D G) (right : side D G v = true)
    (off : v ∉ Set.range (ports D G)) :
    ((rightRows D G v).map R.right_grade).sum % R.rightOrder = (graph D G).degree v % R.rightOrder := by
  rcases v with (v | v) | ⟨⟨(v | v),j⟩,(a | a)⟩
  · cases right
  · rw [old_degree]
    have legal := (D.sourceWord_grade true (G.input.rightMarks v)).trans (G.legal.2 v (host_off D G off))
    exact (Nat.mod_eq_zero_of_dvd (D.sourceRoot_legal true (sourceWord D G (.inr v))
      (G.input.graph.val.rightDegree v) legal)).symm
  · cases right
  · rw [attached_degree]
    exact (D.markedPendant false (label D G ⟨.inl v,j⟩)).oppositeLegal a
  · rw [attached_degree]
    exact (D.markedPendant true (label D G ⟨.inr v,j⟩)).sameLegal a
  · cases right

set_option backward.isDefEq.respectTransparency false in
/-- Number the retained shores of the attached occurrence graph. -/
def assemble : ResidueBoundaryGadget R word := by
  let H := occurrenceGraph D G
  let drawing := Classical.choice (ordered D G)
  let boundary := H.portNumber (ports D G)
  let input : FieldedInput P :=
    { graph := H.planeInput drawing.drawing
      leftMarks := fun v => leftRows D G (H.vertexNumber.symm (.inl v))
      rightMarks := fun v => rightRows D G (H.vertexNumber.symm (.inr v)) }
  refine ⟨input,boundary,fun i => (H.vertexNumber_side (ports D G i)).trans (ports_typed D G i),
    H.planeInput_ordered drawing,?_⟩
  have internal (v : Vertex D G) (off : H.vertexNumber v ∉ Set.range boundary) :
      v ∉ Set.range (ports D G) := by
    rintro ⟨i,eq⟩
    exact off ⟨i,congrArg H.vertexNumber eq⟩
  constructor
  · intro v off
    let a := H.vertexNumber.symm (Sum.inl v)
    have atVertex : H.vertexNumber a = .inl v := H.vertexNumber.apply_symm_apply _
    have sideOf : side D G a = false := by
      have read := H.vertexNumber_side a
      rw [atVertex] at read
      exact read.symm
    have degree := H.vertexDegree_numbered a
    rw [atVertex] at degree
    change input.graph.val.leftDegree v = (graph D G).degree a at degree
    change ((leftRows D G a).map R.left_grade).sum % R.leftOrder = _
    rw [degree]
    exact leftRows_legal D G a sideOf (internal a (by rw [atVertex]; exact off))
  · intro v off
    let a := H.vertexNumber.symm (Sum.inr v)
    have atVertex : H.vertexNumber a = .inr v := H.vertexNumber.apply_symm_apply _
    have sideOf : side D G a = true := by
      have read := H.vertexNumber_side a
      rw [atVertex] at read
      exact read.symm
    have degree := H.vertexDegree_numbered a
    rw [atVertex] at degree
    change input.graph.val.rightDegree v = (graph D G).degree a at degree
    change ((rightRows D G a).map R.right_grade).sum % R.rightOrder = _
    rw [degree]
    exact rightRows_legal D G a sideOf (internal a (by rw [atVertex]; exact off))

/-- The open assembly has unmarked terminals. -/
theorem assemble_unmarked : (assemble D G).UnmarkedTerminals := by
  let H := occurrenceGraph D G
  constructor
  · rintro v ⟨i,hit⟩
    change H.vertexNumber (ports D G i) = Sum.inl v at hit
    change leftRows D G (H.vertexNumber.symm (.inl v)) = []
    have read := (congrArg H.vertexNumber.symm hit).symm.trans (H.vertexNumber.symm_apply_apply _)
    exact congrArg (leftRows D G) read
  · rintro v ⟨i,hit⟩
    change H.vertexNumber (ports D G i) = Sum.inr v at hit
    change rightRows D G (H.vertexNumber.symm (.inr v)) = []
    have read := (congrArg H.vertexNumber.symm hit).symm.trans (H.vertexNumber.symm_apply_apply _)
    exact congrArg (rightRows D G) read

/-- The embedding of the left host vertices into the left vertices of the assembly. -/
def embedLeft : Fin G.input.graph.val.leftVertices ↪ Fin (assemble D G).input.graph.val.leftVertices :=
  ⟨fun v => (occurrenceGraph D G).leftNumber ⟨.inl (.inl v),rfl⟩, fun _ _ eq =>
    Sum.inl.inj (Sum.inl.inj (congrArg Subtype.val ((occurrenceGraph D G).leftNumber.injective eq)))⟩

/-- The embedding of the right host vertices into the right vertices of the assembly. -/
def embedRight : Fin G.input.graph.val.rightVertices ↪ Fin (assemble D G).input.graph.val.rightVertices :=
  ⟨fun v => (occurrenceGraph D G).rightNumber ⟨.inl (.inr v),rfl⟩, fun _ _ eq =>
    Sum.inr.inj (Sum.inl.inj (congrArg Subtype.val ((occurrenceGraph D G).rightNumber.injective eq)))⟩

/-- Every original terminal is retained on its own shore and in its
position in the ordered boundary. -/
theorem assemble_ports (i : Fin arity) :
    Sum.map (embedLeft D G) (embedRight D G) (G.ports i) = (assemble D G).ports i := by
  change _ = (occurrenceGraph D G).vertexNumber (.inl (G.ports i))
  rcases G.ports i with v | v
  · exact ((occurrenceGraph D G).vertexNumber_left ⟨.inl (.inl v),rfl⟩).symm
  · exact ((occurrenceGraph D G).vertexNumber_right ⟨.inl (.inr v),rfl⟩).symm

/-- At an unmarked target terminal the only incidence change is
literal CRT replication of the old edges. -/
theorem assemble_portDegree (bare : G.UnmarkedTerminals) (i : Fin arity) :
    boundaryVertexDegree (assemble D G).input.graph.val ((assemble D G).ports i) =
      D.period.power * boundaryVertexDegree G.input.graph.val (G.ports i) :=
  ((occurrenceGraph D G).vertexDegree_numbered (ports D G i)).trans (port_degree D G bare i)

end
end SymPlGH.TwoSorted.TwoPrimaryMarkLift.Open
