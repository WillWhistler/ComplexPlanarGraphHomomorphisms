module

public import SymPlGH.Problem.Marked.MarkedCopyGathering
public import SymPlGH.Problem.Ordered.OrderedCopyGatheringValue

/-!
# The controlled marked COPY reads one common colour

The degree change takes place at the gathered endpoint. Literal
mark multiplication and the original incidences give the original
tensor with all selected ports pinned to that common colour.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ResidueBoundaryGadget

open PlanarHom.MultiGraph
open PlanarCounting.Statement (toPlanarHomGraph)
open SymPlGH.TwoSorted.TwinPhaseCompletionData (nativeColourTag)
open scoped Classical BigOperators

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {u : Fin (a+(b+1)) → Bool} (G : ResidueBoundaryGadget R u)

private def markedCopyWeight (left : List (Fin P.leftFields.length))
    (right : List (Fin P.rightFields.length)) : Fin (l+r) → P.field.K :=
  Sum.elim (gradedProductTable P.leftFields left) (gradedProductTable P.rightFields right) ∘
    finSumFinEquiv.symm

private def oldMarkedCopyWeight (v : G.CopyGatherInputVertex) : Fin (l+r) → P.field.K :=
  sideSupportedWeight (orderedGraphShore G.input.graph G.ports v)
    (markedCopyWeight (G.copyGatherInputLeftRows v) (G.copyGatherInputRightRows v))

private def newMarkedCopyWeight (v : G.CopyGatherVertex) : Fin (l+r) → P.field.K :=
  markedCopyWeight (G.copyGatherLeftRows v) (G.copyGatherRightRows v)

private theorem gradedProductTable_flatten {X K : Type} [Field K] {n : ℕ}
    (fields : List (X → K)) (rows : Fin n → List (Fin fields.length)) :
    gradedProductTable fields (List.ofFn rows).flatten = ∏ j, gradedProductTable fields (rows j) := by
  simp only [gradedProductTable,List.map_flatten,List.prod_flatten,List.map_ofFn,List.prod_ofFn,
    Function.comp_apply]

private theorem copyGather_supportedWeights (side : Bool)
    (typedTail : ∀ j : Fin (b+1), u (Fin.natAdd a j) = side) :
    (fun v => sideSupportedWeight (G.copyGatherSide side v) (G.newMarkedCopyWeight v)) =
      copyGatherWeight G.oldMarkedCopyWeight := by
  funext v x
  rcases v with i | v
  · induction i using Fin.addCases with
    | left i =>
      rw [copyGatherWeight_kept]
      obtain ⟨left,right⟩ := Prod.mk.inj (G.copyGatherRows_kept i)
      have sideRead := G.copyGatherSide_compatible side typedTail (.inl (Fin.castAdd (b+1) i))
      rw [copyGatherVertex_kept] at sideRead
      simp only [sideRead,newMarkedCopyWeight,oldMarkedCopyWeight,left,right]
    | right j =>
      have last : Fin.natAdd a j = Fin.last a := Fin.ext (by simp)
      rw [last,copyGatherWeight_last]
      obtain ⟨left,right⟩ := Prod.mk.inj G.copyGatherRows_atLast
      have tags (j : Fin (b+1)) :
          orderedGraphShore G.input.graph G.ports (.inl (Fin.natAdd a j)) =
            G.copyGatherSide side (.inl (Fin.last a)) := by
        rw [← G.copyGatherSide_compatible side typedTail,copyGatherVertex_merged]
      by_cases good : nativeColourTag x = boolShoreTag (G.copyGatherSide side (.inl (Fin.last a)))
      · simp only [newMarkedCopyWeight,oldMarkedCopyWeight,sideSupportedWeight,tags,ite_eq_left good,
          left,right,markedCopyWeight,Function.comp_apply,gradedProductTable_flatten]
        cases h : finSumFinEquiv.symm x <;> simp only [Sum.elim_inl,Sum.elim_inr,Fintype.prod_apply]
      · simp only [oldMarkedCopyWeight,sideSupportedWeight,tags,ite_eq_right good]
        exact (Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (b+1))) rfl).symm
  · rfl

set_option backward.isDefEq.respectTransparency false in
private theorem copyGather_readBefore (pins : Fin (a+(b+1)) → Fin l ⊕ Fin r) :
    weightedPinnedGraphValue G.copyGatherInputGraph (symmetricBlock P.block) G.oldMarkedCopyWeight
      Sum.inl (finSumFinEquiv ∘ pins) = G.tensor pins := by
  let old := toPlanarHomGraph (G.input.graph.val.toGraph (Classical.choose G.input.graph.property))
  let e : IncidenceEquiv G.copyGatherInputGraph old :=
    (old.reindexEquiv (orderedPortVertexEquiv G.ports).symm (Equiv.refl G.OldEdge)).symm
  rw [weightedPinnedGraphValue_reindex e]
  have ports : e.vertex ∘ Sum.inl = G.ports := rfl
  have weight : (G.oldMarkedCopyWeight ∘ e.vertex.symm) =
      fun v => sideSupportedWeight (shoreSide v) (mergeShoreWeights
        (fun i => gradedProductTable P.leftFields (G.input.leftMarks i))
        (fun j => gradedProductTable P.rightFields (G.input.rightMarks j)) v) := by
    funext v x
    obtain ⟨x,rfl⟩ := finSumFinEquiv.surjective x
    let number := orderedPortVertexEquiv G.ports
    change sideSupportedWeight (shoreSide (number (number.symm v)))
      (markedCopyWeight (P := P) (Sum.elim G.input.leftMarks (fun _ => []) (number (number.symm v)))
        (Sum.elim (fun _ => []) G.input.rightMarks (number (number.symm v))))
        (finSumFinEquiv x) = _
    rw [Equiv.apply_symm_apply]
    cases v <;> cases x <;>
      simp [markedCopyWeight,sideSupportedWeight,shoreSide,boolShoreTag,mergeShoreWeights]
  rw [ports,weight]
  exact G.occurrenceSum_eq_tensor pins

set_option backward.isDefEq.respectTransparency false in
private theorem copyGather_readAfter (side : Bool)
    (typedTail : ∀ j : Fin (b+1), u (Fin.natAdd a j) = side) (pins : Fin (a+1) → Fin l ⊕ Fin r) :
    weightedPinnedGraphValue G.markedCopyGatherGraph (symmetricBlock P.block)
      (fun p => sideSupportedWeight (G.copyGatherSide side p) (G.newMarkedCopyWeight p))
      G.copyGatherPorts (finSumFinEquiv ∘ pins) = (G.gatherMarkedCopy side typedTail).tensor pins := by
  let O := G.copyGatherOccurrence side typedTail
  let J := G.gatherMarkedCopy side typedTail
  have left : O.leftWeight O.numbering G.newMarkedCopyWeight =
      fun v => gradedProductTable P.leftFields (J.input.leftMarks v) := by
    funext v x
    change G.newMarkedCopyWeight (O.vertexNumber.symm (.inl v)) (finSumFinEquiv (.inl x)) = _
    simp only [newMarkedCopyWeight,markedCopyWeight,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inl]
    rfl
  have right : O.rightWeight O.numbering G.newMarkedCopyWeight =
      fun v => gradedProductTable P.rightFields (J.input.rightMarks v) := by
    funext v y
    change G.newMarkedCopyWeight (O.vertexNumber.symm (.inr v)) (finSumFinEquiv (.inr y)) = _
    simp only [newMarkedCopyWeight,markedCopyWeight,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inr]
    rfl
  have read := O.weightedPinnedGraphValue_eq_numbered O.numbering O.vertexNumber_side P.block
    G.newMarkedCopyWeight G.copyGatherPorts (copyGatherWord u side) (fun _ => rfl) pins
  rw [left,right] at read
  change _ = J.tensor pins
  rw [J.tensor_eq_weightedRead]
  exact read

/-- The exact value of the placed COPY, including wrong-shore pins
and all literal marked and parallel edge weights. -/
theorem gatherMarkedCopy_tensor (side : Bool)
    (typedTail : ∀ j : Fin (b+1), u (Fin.natAdd a j) = side) (pins : Fin (a+1) → Fin l ⊕ Fin r) :
    (G.gatherMarkedCopy side typedTail).tensor pins = G.tensor (copyGatherPins pins) := by
  rw [← G.copyGather_readAfter side typedTail,G.copyGather_supportedWeights side typedTail]
  change weightedPinnedGraphValue (copyGatherGraph G.copyGatherInputGraph) (symmetricBlock P.block)
    (copyGatherWeight G.oldMarkedCopyWeight) Sum.inl (finSumFinEquiv ∘ pins) = _
  rw [weightedPinnedGraphValue_copyGather]
  have read : copyGatherPins (b := b) (finSumFinEquiv ∘ pins) = finSumFinEquiv ∘ copyGatherPins pins := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp only [copyGatherPins,Fin.append_left,Fin.append_right,Function.comp_apply]
  rw [read]
  exact G.copyGather_readBefore _

end SymPlGH.TwoSorted.ResidueBoundaryGadget
