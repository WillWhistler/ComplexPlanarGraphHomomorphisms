module

public import SymPlGH.Problem.Marked.MarkedBinaryStrip

/-!
# Parallel joins of marked residue binaries

The private residue laws are unchanged when the terminals are
identified. At a shared terminal the two literal mark words are
concatenated and its degree is the sum of the two old degrees.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ResidueBoundaryGadget

open PlanarHom PlanarHom.MultiGraph PlanarHom.TwoTerminal
open SymPlGH.TwoSorted.TwinPhaseCompletionData (boundaryVertexDegree)
open scoped Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {word : Fin 2 → Bool}
  (G H : ResidueBoundaryGadget R word)

/-- The private vertices of a parallel join. -/
abbrev ParallelPrivate := G.StripPrivate ⊕ H.StripPrivate

def parallelSide : Bool ⊕ G.ParallelPrivate H → Bool
  | .inl b => G.stripSide (.inl b)
  | .inr (.inl v) => G.stripSide (.inr v)
  | .inr (.inr v) => H.stripSide (.inr v)

theorem parallelSide_left (v : Bool ⊕ G.StripPrivate) :
    G.parallelSide H (parallelLeft v) = G.stripSide v := by cases v <;> rfl

theorem parallelSide_right (v : Bool ⊕ H.StripPrivate) :
    G.parallelSide H (parallelRight v) = H.stripSide v := by
  rcases v with b | v
  · change G.stripSide (.inl b) = H.stripSide (.inl b)
    obtain ⟨i, rfl⟩ := finTwoEquiv.surjective b
    exact (G.stripSide_port i).trans (H.stripSide_port i).symm
  · rfl

/-- The physical parallel graph retains independent private sites. -/
def parallelOccurrence : ShoreOccurrenceGraph (Bool ⊕ G.ParallelPrivate H)
    (Fin G.input.graph.val.edges.length ⊕ Fin H.input.graph.val.edges.length) where
  graph := G.stripGraph.parallel H.stripGraph
  side := G.parallelSide H
  sourceLeft := by
    rintro (e | e)
    · exact (G.parallelSide_left H _).trans (G.stripSide_source e)
    · exact (G.parallelSide_right H _).trans (H.stripSide_source e)
  targetRight := by
    rintro (e | e)
    · exact (G.parallelSide_left H _).trans (G.stripSide_target e)
    · exact (G.parallelSide_right H _).trans (H.stripSide_target e)

/-- The parallel occurrence reads the word letter `word i` at binary strip port `i`. -/
@[simp] theorem parallelOccurrence_port (i : Fin 2) :
    (G.parallelOccurrence H).side (binaryStripPorts _ i) = word i := G.stripSide_port i

def parallelRows {X : Type}
    (first : Bool ⊕ G.StripPrivate → List X) (second : Bool ⊕ H.StripPrivate → List X) :
    Bool ⊕ G.ParallelPrivate H → List X
  | .inl b => first (.inl b) ++ second (.inl b)
  | .inr (.inl v) => first (.inr v)
  | .inr (.inr v) => second (.inr v)

/-- The left rows of a parallel join. -/
def parallelLeftRows := G.parallelRows H G.stripLeftRows H.stripLeftRows

/-- The right rows of a parallel join. -/
def parallelRightRows := G.parallelRows H G.stripRightRows H.stripRightRows

/-- The parallel left row at port `b` is the strip left row of `G` followed by that of `H`. -/
@[simp] theorem parallelLeftRows_port (b : Bool) :
    G.parallelLeftRows H (.inl b) = G.stripLeftRows (.inl b) ++ H.stripLeftRows (.inl b) := rfl

/-- The parallel right row at port `b` is the strip right row of `G` followed by that of `H`. -/
@[simp] theorem parallelRightRows_port (b : Bool) :
    G.parallelRightRows H (.inl b) = G.stripRightRows (.inl b) ++ H.stripRightRows (.inl b) := rfl

private theorem stripLeftRows_legal (v : G.StripPrivate) (left : G.stripSide (.inr v) = false) :
    ((G.stripLeftRows (.inr v)).map R.left_grade).sum % R.leftOrder = G.stripGraph.degree (.inr v) % R.leftOrder := by
  rw [strip_degree, stripVertex_private]
  rcases read : v.val with x | y
  · have off := v.property
    rw [read] at off
    simpa only [stripLeftRows, stripVertex_private, read, Sum.elim_inl, boundaryVertexDegree]
      using G.legal.1 x off
  · simp [stripSide, read, shoreSide] at left

private theorem stripRightRows_legal (v : G.StripPrivate) (right : G.stripSide (.inr v) = true) :
    ((G.stripRightRows (.inr v)).map R.right_grade).sum % R.rightOrder = G.stripGraph.degree (.inr v) % R.rightOrder := by
  rw [strip_degree, stripVertex_private]
  rcases read : v.val with x | y
  · simp [stripSide, read, shoreSide] at right
  · have off := v.property
    rw [read] at off
    simpa only [stripRightRows, stripVertex_private, read, Sum.elim_inr, boundaryVertexDegree]
      using G.legal.2 y off

theorem parallelLeftRows_legal (v : Bool ⊕ G.ParallelPrivate H)
    (left : (G.parallelOccurrence H).side v = false) (off : v ∉ Set.range (binaryStripPorts _)) :
    ((G.parallelLeftRows H v).map R.left_grade).sum % R.leftOrder =
      (G.parallelOccurrence H).graph.degree v % R.leftOrder := by
  rcases v with b | (v | v)
  · obtain ⟨i, rfl⟩ := finTwoEquiv.surjective b
    exact (off ⟨i, rfl⟩).elim
  · change _ = (G.stripGraph.parallel H.stripGraph).degree (.inr (.inl v)) % R.leftOrder
    rw [degree_parallel_left]
    exact G.stripLeftRows_legal v left
  · change _ = (G.stripGraph.parallel H.stripGraph).degree (.inr (.inr v)) % R.leftOrder
    rw [degree_parallel_right]
    exact H.stripLeftRows_legal v left

theorem parallelRightRows_legal (v : Bool ⊕ G.ParallelPrivate H)
    (right : (G.parallelOccurrence H).side v = true) (off : v ∉ Set.range (binaryStripPorts _)) :
    ((G.parallelRightRows H v).map R.right_grade).sum % R.rightOrder =
      (G.parallelOccurrence H).graph.degree v % R.rightOrder := by
  rcases v with b | (v | v)
  · obtain ⟨i, rfl⟩ := finTwoEquiv.surjective b
    exact (off ⟨i, rfl⟩).elim
  · change _ = (G.stripGraph.parallel H.stripGraph).degree (.inr (.inl v)) % R.rightOrder
    rw [degree_parallel_left]
    exact G.stripRightRows_legal v right
  · change _ = (G.stripGraph.parallel H.stripGraph).degree (.inr (.inr v)) % R.rightOrder
    rw [degree_parallel_right]
    exact H.stripRightRows_legal v right

def parallelDrawing : OrderedPortDrawing (G.parallelOccurrence H).graph (binaryStripPorts _) :=
  binaryStripOrderedDrawing ((Classical.choice G.stripGraph_exists_drawing).parallel
    (Classical.choice H.stripGraph_exists_drawing))

set_option backward.isDefEq.respectTransparency false in
/-- The numbered parallel join has the same ordered shore word. -/
def joinParallel : ResidueBoundaryGadget R word := by
  let O := G.parallelOccurrence H
  let ports := O.portNumber (binaryStripPorts _)
  let D := G.parallelDrawing H
  let input : FieldedInput P :=
    ⟨O.planeInput D.drawing,
      fun v => G.parallelLeftRows H (O.vertexNumber.symm (.inl v)),
      fun v => G.parallelRightRows H (O.vertexNumber.symm (.inr v))⟩
  refine ⟨input, ports, fun i => (O.vertexNumber_side (binaryStripPorts _ i)).trans (G.parallelOccurrence_port H i),
    O.planeInput_ordered D, ?_⟩
  have privateSite (v : Bool ⊕ G.ParallelPrivate H) (off : O.vertexNumber v ∉ Set.range ports) :
      v ∉ Set.range (binaryStripPorts _) := by
    rintro ⟨i, h⟩
    exact off ⟨i, congrArg O.vertexNumber h⟩
  constructor
  · intro v off
    let a := O.vertexNumber.symm (Sum.inl v)
    have place : O.vertexNumber a = .inl v := O.vertexNumber.apply_symm_apply _
    have left : O.side a = false := by rw [← O.vertexNumber_side a, place]; rfl
    have degree := O.vertexDegree_numbered a
    rw [place] at degree
    change input.graph.val.leftDegree v = O.graph.degree a at degree
    change ((G.parallelLeftRows H a).map R.left_grade).sum % R.leftOrder = input.graph.val.leftDegree v % R.leftOrder
    rw [degree]
    exact G.parallelLeftRows_legal H a left (privateSite a (place ▸ off))
  · intro v off
    let a := O.vertexNumber.symm (Sum.inr v)
    have place : O.vertexNumber a = .inr v := O.vertexNumber.apply_symm_apply _
    have right : O.side a = true := by rw [← O.vertexNumber_side a, place]; rfl
    have degree := O.vertexDegree_numbered a
    rw [place] at degree
    change input.graph.val.rightDegree v = O.graph.degree a at degree
    change ((G.parallelRightRows H a).map R.right_grade).sum % R.rightOrder = input.graph.val.rightDegree v % R.rightOrder
    rw [degree]
    exact G.parallelRightRows_legal H a right (privateSite a (place ▸ off))

/-- Charges add only at the two exposed vertices. -/
theorem joinParallel_portDegree (i : Fin 2) :
    boundaryVertexDegree (G.joinParallel H).input.graph.val ((G.joinParallel H).ports i) =
      boundaryVertexDegree G.input.graph.val (G.ports i) + boundaryVertexDegree H.input.graph.val (H.ports i) := by
  change boundaryVertexDegree (G.parallelOccurrence H).code
    ((G.parallelOccurrence H).vertexNumber (binaryStripPorts _ i)) = _
  rw [(G.parallelOccurrence H).vertexDegree_numbered]
  change (G.stripGraph.parallel H.stripGraph).degree (.inl (finTwoEquiv i)) = _
  rw [degree_parallel_terminal, G.strip_degree, H.strip_degree]
  simp only [← show binaryStripPorts G.StripPrivate i = .inl (finTwoEquiv i) from rfl,
    G.stripVertex_port, ← show binaryStripPorts H.StripPrivate i = .inl (finTwoEquiv i) from rfl, H.stripVertex_port]

end SymPlGH.TwoSorted.ResidueBoundaryGadget
