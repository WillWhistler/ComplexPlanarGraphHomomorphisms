module

public import SymPlGH.Problem.Marked.MarkedCopyGathering
public import Mathlib.Data.ZMod.Basic

/-!
# The current of the marked COPY root

Incidence degree and the grade of concatenated marks both add.
This gives the exact compensated current on the retained root.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ResidueBoundaryGadget

open PlanarHom.MultiGraph
open SymPlGH.TwoSorted.TwinPhaseCompletionData (boundaryVertexDegree)
open scoped Classical BigOperators

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {u : Fin (a+(b+1)) → Bool} (G : ResidueBoundaryGadget R u)
  (side : Bool) (typedTail : ∀ j : Fin (b+1), u (Fin.natAdd a j) = side)

set_option backward.isDefEq.respectTransparency false in
private theorem gatherMarkedCopy_degree (i : Fin (a+1)) :
    let J := G.gatherMarkedCopy side typedTail
    boundaryVertexDegree J.input.graph.val (J.ports i) = G.markedCopyGatherGraph.degree (.inl i) :=
  (G.copyGatherOccurrence side typedTail).vertexDegree_numbered (.inl i)

/-- Each position of the old exterior prefix has its old incidence
degree, at the same position of the gathered word. -/
theorem gatherMarkedCopy_degree_kept (i : Fin a) :
    let J := G.gatherMarkedCopy side typedTail
    boundaryVertexDegree J.input.graph.val (J.ports (Fin.castAdd 1 i)) =
      boundaryVertexDegree G.input.graph.val (G.ports (Fin.castAdd (b+1) i)) := by
  dsimp only
  rw [G.gatherMarkedCopy_degree side typedTail]
  change (copyGatherGraph G.copyGatherInputGraph).degree _ = _
  rw [copyGather_degree_kept,G.copy_gather_input_degree,orderedPortVertexEquiv_inl]

/-- The root degree of the gathered copy is the sum of the degrees of the gathered ports. -/
theorem gatherMarkedCopy_degree_root :
    let J := G.gatherMarkedCopy side typedTail
    boundaryVertexDegree J.input.graph.val (J.ports (Fin.last a)) =
      ∑ j : Fin (b+1), G.copyGatherInputGraph.degree (.inl (Fin.natAdd a j)) :=
  (G.gatherMarkedCopy_degree side typedTail _).trans (copyGather_degree_root G.copyGatherInputGraph)

set_option backward.isDefEq.respectTransparency false in
private theorem gatherMarkedCopy_leftMarks_grade (i)
    (root : (G.gatherMarkedCopy side typedTail).ports (Fin.last a) = .inl i) :
    (((G.gatherMarkedCopy side typedTail).input.leftMarks i).map R.left_grade).sum =
      ∑ j : Fin (b+1), ((G.copyGatherInputLeftRows (.inl (Fin.natAdd a j))).map R.left_grade).sum := by
  let O := G.copyGatherOccurrence side typedTail
  change O.vertexNumber (.inl (Fin.last a)) = .inl i at root
  change ((G.copyGatherLeftRows (O.vertexNumber.symm (.inl i))).map R.left_grade).sum = _
  obtain ⟨left,_⟩ := Prod.mk.inj G.copyGatherRows_atLast
  rw [← root,Equiv.symm_apply_apply,left]
  simp only [List.map_flatten,List.sum_flatten,List.map_ofFn,List.sum_ofFn,Function.comp_apply]

set_option backward.isDefEq.respectTransparency false in
private theorem gatherMarkedCopy_rightMarks_grade (i)
    (root : (G.gatherMarkedCopy side typedTail).ports (Fin.last a) = .inr i) :
    (((G.gatherMarkedCopy side typedTail).input.rightMarks i).map R.right_grade).sum =
      ∑ j : Fin (b+1), ((G.copyGatherInputRightRows (.inl (Fin.natAdd a j))).map R.right_grade).sum := by
  let O := G.copyGatherOccurrence side typedTail
  change O.vertexNumber (.inl (Fin.last a)) = .inr i at root
  change ((G.copyGatherRightRows (O.vertexNumber.symm (.inr i))).map R.right_grade).sum = _
  obtain ⟨_,right⟩ := Prod.mk.inj G.copyGatherRows_atLast
  rw [← root,Equiv.symm_apply_apply,right]
  simp only [List.map_flatten,List.sum_flatten,List.map_ofFn,List.sum_ofFn,Function.comp_apply]

/-- The left compensated current is the sum of the old left currents. -/
theorem gatherMarkedCopy_leftCurrent (i)
    (root : (G.gatherMarkedCopy side typedTail).ports (Fin.last a) = .inl i) :
    let J := G.gatherMarkedCopy side typedTail
    (J.input.graph.val.leftDegree i : ZMod R.leftOrder) - ((J.input.leftMarks i).map R.left_grade).sum =
      ∑ j : Fin (b+1), ((G.copyGatherInputGraph.degree (.inl (Fin.natAdd a j)) : ZMod R.leftOrder) -
        ((G.copyGatherInputLeftRows (.inl (Fin.natAdd a j))).map R.left_grade).sum) := by
  dsimp only
  have degree := G.gatherMarkedCopy_degree_root side typedTail
  dsimp only at degree
  rw [root] at degree
  change (G.gatherMarkedCopy side typedTail).input.graph.val.leftDegree i = _ at degree
  rw [degree,G.gatherMarkedCopy_leftMarks_grade side typedTail i root,
    Nat.cast_sum,Nat.cast_sum,Finset.sum_sub_distrib]

/-- The right compensated current is the sum of the old right currents. -/
theorem gatherMarkedCopy_rightCurrent (i)
    (root : (G.gatherMarkedCopy side typedTail).ports (Fin.last a) = .inr i) :
    let J := G.gatherMarkedCopy side typedTail
    (J.input.graph.val.rightDegree i : ZMod R.rightOrder) - ((J.input.rightMarks i).map R.right_grade).sum =
      ∑ j : Fin (b+1), ((G.copyGatherInputGraph.degree (.inl (Fin.natAdd a j)) : ZMod R.rightOrder) -
        ((G.copyGatherInputRightRows (.inl (Fin.natAdd a j))).map R.right_grade).sum) := by
  dsimp only
  have degree := G.gatherMarkedCopy_degree_root side typedTail
  dsimp only at degree
  rw [root] at degree
  change (G.gatherMarkedCopy side typedTail).input.graph.val.rightDegree i = _ at degree
  rw [degree,G.gatherMarkedCopy_rightMarks_grade side typedTail i root,
    Nat.cast_sum,Nat.cast_sum,Finset.sum_sub_distrib]

end SymPlGH.TwoSorted.ResidueBoundaryGadget
