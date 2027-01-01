module

public import SymPlGH.Problem.Marked.MarkedDisjointUnion
public import SymPlGH.Problem.TwoSorted.TwoSortedCompletedUnionWriter

/-!
# Ordered marked union in consecutive vertex numbering

The vertex numbers of the second piece are shifted by the first
piece's two shore sizes. Its original edge and mark lists retain
their order. The same interval join supplies an ordered drawing in
these literal numbers.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ResidueBoundaryGadget

open PlanarHom.MultiGraph
open PlanarCounting.Statement (toPlanarHomGraph)
open scoped Classical BigOperators

variable {a b l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    {u : Fin a → Bool} {v : Fin b → Bool}
    (G : ResidueBoundaryGadget R u) (H : ResidueBoundaryGadget R v)

set_option backward.isDefEq.respectTransparency false in
private def componentVertex : G.MarkedSeamVertex (a := a) (b := 0) (c := b) H.reverseOrderedMarked ≃ G.OldVertex ⊕ H.OldVertex where
  toFun
    | .inl i => Fin.addCases
        (fun j => .inl (G.seamPieceNumber (b := 0) (.inl j)))
        (fun j => .inr ((H.reverseOrderedMarked).seamPieceNumber (b := 0) (.inl j.rev))) i
    | .inr (.inl i) => i.elim0
    | .inr (.inr (.inl p)) => .inl p.val
    | .inr (.inr (.inr p)) => .inr p.val
  invFun
    | .inl x => seamLeft ((G.seamPieceNumber (b := 0)).symm x)
    | .inr y => seamRight (((H.reverseOrderedMarked).seamPieceNumber (b := 0)).symm y)
  left_inv := by
    rintro (i | (j | (p | p)))
    · refine Fin.addCases (fun k => ?_) (fun k => ?_) i
      · simp only [Fin.addCases_left, Equiv.symm_apply_apply, seamLeft]
      · simp only [Fin.addCases_right, Equiv.symm_apply_apply, seamRight, Fin.rev_rev]
    · exact j.elim0
    · change seamLeft ((G.seamPieceNumber (b := 0)).symm p.val) = _
      rw [← G.seamPieceNumber_private (b := 0) p,Equiv.symm_apply_apply]
      rfl
    · change seamRight (((H.reverseOrderedMarked).seamPieceNumber (b := 0)).symm p.val) = _
      rw [← (H.reverseOrderedMarked).seamPieceNumber_private (b := 0) p,Equiv.symm_apply_apply]
      rfl
  right_inv := by
    rintro (x | y)
    · obtain ⟨s,rfl⟩ := (G.seamPieceNumber (b := 0)).surjective x
      simp only [Equiv.symm_apply_apply]
      rcases s with j | (j | p)
      · simp only [seamLeft,Fin.addCases_left]
      · exact j.elim0
      · rfl
    · obtain ⟨s,rfl⟩ := ((H.reverseOrderedMarked).seamPieceNumber (b := 0)).surjective y
      simp only [Equiv.symm_apply_apply]
      rcases s with j | (j | p)
      · simp only [seamRight,Fin.addCases_right,Fin.rev_rev]
      · exact j.elim0
      · rfl

set_option backward.isDefEq.respectTransparency false in
private theorem componentVertex_left (x : G.SeamPieceVertex (b := 0)) :
    G.componentVertex H (seamLeft x) = .inl ((G.seamPieceNumber (b := 0)) x) := by
  rcases x with i | (i | p)
  · simp only [seamLeft,componentVertex,Equiv.coe_fn_mk,Fin.addCases_left]
  · exact i.elim0
  · exact congrArg Sum.inl (G.seamPieceNumber_private (b := 0) p).symm

set_option backward.isDefEq.respectTransparency false in
private theorem componentVertex_right (y : (H.reverseOrderedMarked).SeamPieceVertex (b := 0)) :
    G.componentVertex H (seamRight y) = .inr (((H.reverseOrderedMarked).seamPieceNumber (b := 0)) y) := by
  rcases y with i | (i | p)
  · simp only [seamRight,componentVertex,Equiv.coe_fn_mk,Fin.addCases_right,Fin.rev_rev]
  · exact i.elim0
  · exact congrArg Sum.inr (H.reverseOrderedMarked.seamPieceNumber_private (b := 0) p).symm

set_option backward.isDefEq.respectTransparency false in
private def componentIncidence :
    IncidenceEquiv (G.markedSeamGraph (a := a) (b := 0) (c := b) H.reverseOrderedMarked)
      ((toPlanarHomGraph (G.input.graph.val.toGraph (Classical.choose G.input.graph.property))).disjointUnion
        (toPlanarHomGraph (H.input.graph.val.toGraph (Classical.choose H.input.graph.property)))) where
  vertex := G.componentVertex H
  edge := Equiv.refl _
  src_eq := by
    rintro (e | e)
    · change Sum.inl _ = G.componentVertex H (seamLeft ((G.seamPiece (b := 0)).src e))
      rw [componentVertex_left]
      exact congrArg Sum.inl ((G.seamPieceIncidence (b := 0)).src_eq e)
    · change Sum.inr _ = G.componentVertex H (seamRight (((H.reverseOrderedMarked).seamPiece (b := 0)).src e))
      rw [componentVertex_right]
      exact congrArg Sum.inr (((H.reverseOrderedMarked).seamPieceIncidence (b := 0)).src_eq e)
  dst_eq := by
    rintro (e | e)
    · change Sum.inl _ = G.componentVertex H (seamLeft ((G.seamPiece (b := 0)).dst e))
      rw [componentVertex_left]
      exact congrArg Sum.inl ((G.seamPieceIncidence (b := 0)).dst_eq e)
    · change Sum.inr _ = G.componentVertex H (seamRight (((H.reverseOrderedMarked).seamPiece (b := 0)).dst e))
      rw [componentVertex_right]
      exact congrArg Sum.inr (((H.reverseOrderedMarked).seamPieceIncidence (b := 0)).dst_eq e)

abbrev NumberedMarkedDisjointUnion.joined := G.input.disjointUnion H.input
open NumberedMarkedDisjointUnion
abbrev NumberedMarkedDisjointUnion.renumber := G.input.graph.val.disjointUnionVertexEquiv H.input.graph.val

/-- The original socket names under consecutive shore numbering. -/
def numberedDisjointPorts : Fin (a+b) ↪ ShoreVertices (joined G H).graph.val :=
  (finSumFinEquiv : Fin a ⊕ Fin b ≃ Fin (a+b)).symm.toEmbedding.trans
    ((G.ports.sumMap H.ports).trans (renumber G H).toEmbedding)

/-- The first ports of a numbered disjoint union are the renumbered ports of the first gadget. -/
@[simp] theorem numberedDisjointPorts_left (i : Fin a) :
    G.numberedDisjointPorts H (Fin.castAdd b i) = renumber G H (.inl (G.ports i)) := by
  simp only [numberedDisjointPorts,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,
    finSumFinEquiv_symm_apply_castAdd]
  rfl

/-- The last ports of a numbered disjoint union are the renumbered ports of the second gadget. -/
@[simp] theorem numberedDisjointPorts_right (i : Fin b) :
    G.numberedDisjointPorts H (Fin.natAdd a i) = renumber G H (.inr (H.ports i)) := by
  simp only [numberedDisjointPorts,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,
    finSumFinEquiv_symm_apply_natAdd]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem componentPorts (i : Fin (a+b)) :
    G.componentVertex H (G.markedSeamPorts (a := a) (b := 0) (c := b) H.reverseOrderedMarked i) =
      (finSumFinEquiv.symm i).map G.ports H.ports := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [markedSeamPorts,Function.Embedding.coeFn_mk,componentVertex,Equiv.coe_fn_mk,
      Fin.addCases_left,seamPieceNumber_kept,finSumFinEquiv_symm_apply_castAdd,Sum.map_inl]
    rfl
  · simp only [markedSeamPorts,Function.Embedding.coeFn_mk,componentVertex,Equiv.coe_fn_mk,
      Fin.addCases_right,seamPieceNumber_kept,finSumFinEquiv_symm_apply_natAdd,Sum.map_inr]
    change Sum.inr (H.ports (Fin.castAdd 0 _).rev) = _
    exact congrArg (Sum.inr ∘ H.ports) (Fin.rev_rev j)

theorem numberedDisjoint_ordered : (joined G H).graph.HasOrderedBoundary (G.numberedDisjointPorts H) := by
  let e := (G.componentIncidence H).trans (G.input.graph.val.disjointUnionIncidenceEquiv H.input.graph.val
    (Classical.choose G.input.graph.property) (Classical.choose H.input.graph.property))
  let D := (G.markedSeamDrawing (a := a) (b := 0) (c := b) H.reverseOrderedMarked).transport e
  have ports : SymPlGH.OrderedPortDrawing.renamedPorts (G.markedSeamPorts (a := a) (b := 0) (c := b) H.reverseOrderedMarked)
      e.vertex e.vertex.injective = G.numberedDisjointPorts H := by
    apply Function.Embedding.ext
    intro i
    change renumber G H (G.componentVertex H (G.markedSeamPorts (a := a) (b := 0) (c := b) H.reverseOrderedMarked i)) = _
    rw [G.componentPorts H]
    rfl
  refine ⟨D.drawing,D.nonnegative,D.curves,?_,?_⟩
  · rw [← ports]
    exact D.axis
  · rw [← ports]
    exact D.order

theorem numberedDisjoint_legal :
    R.LawOffBoundary (joined G H) (Set.range (G.numberedDisjointPorts H)) := by
  have offLeft (x : G.OldVertex)
      (h : renumber G H (.inl x) ∉ Set.range (G.numberedDisjointPorts H)) : x ∉ Set.range G.ports := by
    rintro ⟨i,rfl⟩
    exact h ⟨Fin.castAdd b i,G.numberedDisjointPorts_left H i⟩
  have offRight (x : H.OldVertex)
      (h : renumber G H (.inr x) ∉ Set.range (G.numberedDisjointPorts H)) : x ∉ Set.range H.ports := by
    rintro ⟨i,rfl⟩
    exact h ⟨Fin.natAdd a i,G.numberedDisjointPorts_right H i⟩
  constructor
  · intro i
    refine Fin.addCases (fun j h => ?_) (fun j h => ?_) i
    · simpa only [joined,FieldedInput.disjointUnion,PlaneInput.disjointUnion,Fin.addCases_left,GraphCode.disjointUnion_leftDegree_inl]
        using G.legal.1 j (offLeft (.inl j) h)
    · simpa only [joined,FieldedInput.disjointUnion,PlaneInput.disjointUnion,Fin.addCases_right,
        GraphCode.disjointUnion_leftDegree_inr _ _ (Classical.choose G.input.graph.property)]
        using H.legal.1 j (offRight (.inl j) h)
  · intro i
    refine Fin.addCases (fun j h => ?_) (fun j h => ?_) i
    · simpa only [joined,FieldedInput.disjointUnion,PlaneInput.disjointUnion,Fin.addCases_left,GraphCode.disjointUnion_rightDegree_inl]
        using G.legal.2 j (offLeft (.inr j) h)
    · simpa only [joined,FieldedInput.disjointUnion,PlaneInput.disjointUnion,Fin.addCases_right,
        GraphCode.disjointUnion_rightDegree_inr _ _ (Classical.choose G.input.graph.property)]
        using H.legal.2 j (offRight (.inr j) h)

/-- Form the planar disjoint union with literal consecutive vertex
numbers, unchanged mark rows, and the two original contours. -/
def numberedDisjoint : ResidueBoundaryGadget R (Fin.append u v) where
  input := joined G H
  ports := G.numberedDisjointPorts H
  typed i := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [numberedDisjointPorts_left,Fin.append_left,← G.typed j]
      cases G.ports j <;> rfl
    · rw [numberedDisjointPorts_right,Fin.append_right,← H.typed j]
      cases H.ports j <;> rfl
  ordered := G.numberedDisjoint_ordered H
  legal := G.numberedDisjoint_legal H

end SymPlGH.TwoSorted.ResidueBoundaryGadget
