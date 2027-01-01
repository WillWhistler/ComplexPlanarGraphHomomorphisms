module

public import SymPlGH.Problem.Ordered.OrderedBoundarySeamDegree
public import SymPlGH.Problem.Native.NativeBoundarySeam
public import SymPlGH.Problem.TwoSorted.TwoSortedNumberedOpenRead

/-!
# Ordered seam of marked occurrence graphs

Retain the old port and private vertex names until after gluing.
The new seam sites inherit the concatenation of both old mark
words. All other vertices keep their original mark words.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ResidueBoundaryGadget

open PlanarHom PlanarHom.MultiGraph
open PlanarCounting.Statement (toPlanarHomGraph)
open SymPlGH.TwoSorted.TwinPhaseCompletionData (boundaryVertexDegree)
open scoped Classical

variable {l r a b c n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {word : Fin n → Bool}

/-- The vertices of the gadget. -/
abbrev OldVertex (G : ResidueBoundaryGadget R word) := ShoreVertices G.input.graph.val

/-- The vertices that are not ports. -/
abbrev PrivateVertex (G : ResidueBoundaryGadget R word) :=
  {v : G.OldVertex // v ∉ Set.range G.ports}

/-- The edges of the gadget. -/
abbrev OldEdge (G : ResidueBoundaryGadget R word) := Fin G.input.graph.val.edges.length

section Piece

variable {u : Fin (a+b) → Bool} (G : ResidueBoundaryGadget R u)

/-- The kept interval, joined interval, and private vertices of
one piece, before renumbering its incidences. -/
abbrev SeamPieceVertex := Fin a ⊕ (Fin b ⊕ G.PrivateVertex)

/-- The seam piece of the gadget. -/
def seamPiece : MultiGraph G.SeamPieceVertex G.OldEdge :=
  splitBoundaryGraph (graphWithOrderedPorts G.input.graph G.ports)

/-- The vertices of the seam piece are the old vertices. -/
def seamPieceNumber : G.SeamPieceVertex ≃ G.OldVertex :=
  splitBoundaryVertexEquiv.trans (orderedPortVertexEquiv G.ports)

/-- The incidence equivalence of the seam piece. -/
def seamPieceIncidence :
    IncidenceEquiv G.seamPiece
      (toPlanarHomGraph (G.input.graph.val.toGraph (Classical.choose G.input.graph.property))) where
  vertex := G.seamPieceNumber
  edge := Equiv.refl _
  src_eq e := by
    simp only [seamPieceNumber,seamPiece,splitBoundaryGraph,graphWithOrderedPorts,MultiGraph.reindex,
      Equiv.refl_symm,Equiv.refl_apply,
      Equiv.trans_apply,Equiv.apply_symm_apply]
  dst_eq e := by
    simp only [seamPieceNumber,seamPiece,splitBoundaryGraph,graphWithOrderedPorts,MultiGraph.reindex,
      Equiv.refl_symm,Equiv.refl_apply,
      Equiv.trans_apply,Equiv.apply_symm_apply]

/-- The seam number of a kept port is its port vertex. -/
@[simp] theorem seamPieceNumber_kept (i : Fin a) :
    G.seamPieceNumber (.inl i) = G.ports (Fin.castAdd b i) := by
  simp [seamPieceNumber]

/-- The seam number of a shared port is its port vertex. -/
@[simp] theorem seamPieceNumber_shared (j : Fin b) :
    G.seamPieceNumber (.inr (.inl j)) = G.ports (Fin.natAdd a j) := by
  simp [seamPieceNumber]

/-- The seam number of a private vertex is the vertex. -/
@[simp] theorem seamPieceNumber_private (v : G.PrivateVertex) :
    G.seamPieceNumber (.inr (.inr v)) = v.val := by
  simp [seamPieceNumber]

/-- The shore of a seam piece vertex. -/
def seamPieceSide (v : G.SeamPieceVertex) : Bool :=
  shoreSide (G.seamPieceNumber v)

/-- Every seam edge starts on the first side. -/
theorem seamPiece_source (e : G.OldEdge) : G.seamPieceSide (G.seamPiece.src e) = false := by
  change shoreSide (G.seamPieceIncidence.vertex (G.seamPiece.src e)) = false
  rw [← G.seamPieceIncidence.src_eq]
  rfl

/-- Every seam edge ends on the second side. -/
theorem seamPiece_target (e : G.OldEdge) : G.seamPieceSide (G.seamPiece.dst e) = true := by
  change shoreSide (G.seamPieceIncidence.vertex (G.seamPiece.dst e)) = true
  rw [← G.seamPieceIncidence.dst_eq]
  rfl

/-- The degree of a seam piece vertex is its boundary degree. -/
theorem seamPiece_degree (v : G.SeamPieceVertex) :
    G.seamPiece.degree v = boundaryVertexDegree G.input.graph.val (G.seamPieceNumber v) := by
  rw [← G.seamPieceIncidence.degree_eq]
  change (toPlanarHomGraph (G.input.graph.val.toGraph (Classical.choose G.input.graph.property))).degree
    (G.seamPieceNumber v) = _
  rcases read : G.seamPieceNumber v with i | j
  · exact (G.input.graph.val.leftDegree_eq_multigraphDegree (Classical.choose G.input.graph.property) i).symm
  · exact (G.input.graph.val.rightDegree_eq_multigraphDegree (Classical.choose G.input.graph.property) j).symm

/-- Read the left rows under the original numbers. Right rows
are kept in their own type. -/
def seamPieceLeftRows (v : G.SeamPieceVertex) : List (Fin P.leftFields.length) :=
  Sum.elim G.input.leftMarks (fun _ => []) (G.seamPieceNumber v)

/-- The right rows of a seam piece vertex. -/
def seamPieceRightRows (v : G.SeamPieceVertex) : List (Fin P.rightFields.length) :=
  Sum.elim (fun _ => []) G.input.rightMarks (G.seamPieceNumber v)

end Piece

variable {u : Fin (a+b) → Bool} {v : Fin (c+b) → Bool}
  (G : ResidueBoundaryGadget R u) (H : ResidueBoundaryGadget R v)

/-- The shared vertices are private in the joined graph. No
other old vertex is identified. -/
abbrev MarkedSeamVertex := Fin (a+c) ⊕ (Fin b ⊕ (G.PrivateVertex ⊕ H.PrivateVertex))

/-- The edges of the seam of two gadgets. -/
abbrev MarkedSeamEdge := G.OldEdge ⊕ H.OldEdge

/-- The seam graph of two gadgets. -/
def markedSeamGraph : MultiGraph (G.MarkedSeamVertex H) (G.MarkedSeamEdge H) :=
  boundarySeamGraph G.seamPiece H.seamPiece

/-- The shore of a seam vertex. -/
def markedSeamSide : G.MarkedSeamVertex H → Bool :=
  boundarySeamSort G.seamPieceSide H.seamPieceSide

/-- Matched shared ports of the two pieces agree in the seam. -/
theorem markedSeam_match (matched : ∀ j : Fin b, u (Fin.natAdd a j) = v (Fin.natAdd c j))
    (j : Fin b) :
    G.seamPieceSide (.inr (.inl j)) = H.seamPieceSide (.inr (.inl j)) := by
  simp only [seamPieceSide,seamPieceNumber_shared,G.typed,H.typed,matched]

/-- The occurrence chart of the seam. -/
def markedSeamOccurrence
    (matched : ∀ j : Fin b, u (Fin.natAdd a j) = v (Fin.natAdd c j)) :
    ShoreOccurrenceGraph (G.MarkedSeamVertex H) (G.MarkedSeamEdge H) where
  graph := G.markedSeamGraph H
  side := G.markedSeamSide H
  sourceLeft := by
    rintro (e | e)
    · change boundarySeamSort _ _ (seamLeft (G.seamPiece.src e)) = false
      rw [boundarySeamSort_left]
      exact G.seamPiece_source e
    · change boundarySeamSort _ _ (seamRight (H.seamPiece.src e)) = false
      rw [boundarySeamSort_right _ _ (G.markedSeam_match H matched)]
      exact H.seamPiece_source e
  targetRight := by
    rintro (e | e)
    · change boundarySeamSort _ _ (seamLeft (G.seamPiece.dst e)) = true
      rw [boundarySeamSort_left]
      exact G.seamPiece_target e
    · change boundarySeamSort _ _ (seamRight (H.seamPiece.dst e)) = true
      rw [boundarySeamSort_right _ _ (G.markedSeam_match H matched)]
      exact H.seamPiece_target e

/-- The exact ordinary exterior order of the two pieces. -/
def markedSeamPorts : Fin (a+c) ↪ G.MarkedSeamVertex H :=
  ⟨Sum.inl,Sum.inl_injective⟩

/-- The `i`-th port of the marked seam lies on the side given by the boundary seam word of the two
    pieces at `i`. -/
theorem markedSeamPorts_typed (i : Fin (a+c)) :
    G.markedSeamSide H (G.markedSeamPorts H i) = boundarySeamWord u v i := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [markedSeamSide,markedSeamPorts,Function.Embedding.coeFn_mk,boundarySeamSort,
      Fin.addCases_left,boundarySeamWord,Fin.append_left,seamPieceSide,seamPieceNumber_kept,G.typed]
  · simp only [markedSeamSide,markedSeamPorts,Function.Embedding.coeFn_mk,boundarySeamSort,
      Fin.addCases_right,boundarySeamWord,Fin.append_right,seamPieceSide,seamPieceNumber_kept,H.typed]

/-- Actual ordered drawing of the joined marked occurrence graph. -/
def markedSeamDrawing : OrderedPortDrawing (G.markedSeamGraph H) (G.markedSeamPorts H) := by
  let D := SplitBoundaryDrawing.joinOrderedSeam
    (Classical.choice (exists_graphWithOrderedPorts_drawing G.input.graph G.ports G.ordered))
    (Classical.choice (exists_graphWithOrderedPorts_drawing H.input.graph H.ports H.ordered))
  refine ⟨D.drawing, ?_, D.privateCurves, D.boundaryAxis, D.boundaryOrder⟩
  rintro (i | p)
  · exact (D.boundaryAxis i).ge
  · exact (D.privateVertices p).le

def collectSeamRows {M : Type} (left : G.SeamPieceVertex → List M)
    (right : H.SeamPieceVertex → List M) : G.MarkedSeamVertex H → List M
  | .inl i => Fin.addCases (fun j => left (.inl j)) (fun j => right (.inl j.rev)) i
  | .inr (.inl j) => left (.inr (.inl j)) ++ right (.inr (.inl j))
  | .inr (.inr (.inl p)) => left (.inr (.inr p))
  | .inr (.inr (.inr p)) => right (.inr (.inr p))

/-- The left rows of a seam vertex. -/
def markedSeamLeftRows : G.MarkedSeamVertex H → List (Fin P.leftFields.length) :=
  G.collectSeamRows H G.seamPieceLeftRows H.seamPieceLeftRows

/-- The right rows of a seam vertex. -/
def markedSeamRightRows : G.MarkedSeamVertex H → List (Fin P.rightFields.length) :=
  G.collectSeamRows H G.seamPieceRightRows H.seamPieceRightRows

/-- The left rows of a shared seam vertex combine the rows of the two pieces. -/
theorem markedSeamLeftRows_shared (j : Fin b) :
    G.markedSeamLeftRows H (.inr (.inl j)) =
      G.seamPieceLeftRows (.inr (.inl j)) ++ H.seamPieceLeftRows (.inr (.inl j)) := rfl

/-- The right rows of a shared seam vertex combine the rows of the two pieces. -/
theorem markedSeamRightRows_shared (j : Fin b) :
    G.markedSeamRightRows H (.inr (.inl j)) =
      G.seamPieceRightRows (.inr (.inl j)) ++ H.seamPieceRightRows (.inr (.inl j)) := rfl

/-- A kept port `i` of the first piece has in the marked seam the left and right rows it has in the
    first seam piece. -/
theorem markedSeamRows_kept_left (i : Fin a) :
    (G.markedSeamLeftRows H (.inl (Fin.castAdd c i)),
      G.markedSeamRightRows H (.inl (Fin.castAdd c i))) =
      (G.seamPieceLeftRows (.inl i), G.seamPieceRightRows (.inl i)) := by
  simp only [markedSeamLeftRows,markedSeamRightRows,collectSeamRows,Fin.addCases_left]

/-- A kept port `i` of the second piece, placed after the kept ports of the first, has in the
    marked seam the rows of the reversed port `i.rev` of the second seam piece. -/
theorem markedSeamRows_kept_right (i : Fin c) :
    (G.markedSeamLeftRows H (.inl (Fin.natAdd a i)),
      G.markedSeamRightRows H (.inl (Fin.natAdd a i))) =
      (H.seamPieceLeftRows (.inl i.rev), H.seamPieceRightRows (.inl i.rev)) := by
  simp only [markedSeamLeftRows,markedSeamRightRows,collectSeamRows,Fin.addCases_right]

end SymPlGH.TwoSorted.ResidueBoundaryGadget
