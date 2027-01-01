module

public import SymPlGH.Problem.TwoSorted.TwoSortedOccurrenceValues
public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedBoundaryGauge

/-!
# Weighted occurrence sums for numbered open graphs

The supplied weights on the two shores read the same pinned tensor
in the original numbered graph and the ambient occurrence graph.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (toPlanarHomGraph)
open PlanarHom.MultiGraph
open scoped Classical

namespace GraphCode

/-- A valid graph code as a shore occurrence graph. -/
def shoreOccurrence (g : GraphCode) (valid : g.Valid) :
    ShoreOccurrenceGraph (ShoreVertices g) (Fin g.edges.length) :=
  ⟨toPlanarHomGraph (g.toGraph valid),shoreSide,fun _ => rfl,fun _ => rfl⟩

end GraphCode

variable {leftCount rightCount l r : ℕ} {K : Type} [Field K]

/-- Read the two local weight arrays in the combined colour
domain. Unsupported entries are zero. -/
def mergeShoreWeights (left : Fin leftCount → Fin l → K) (right : Fin rightCount → Fin r → K)
    (v : Fin leftCount ⊕ Fin rightCount) (colour : Fin (l+r)) : K :=
  match v,finSumFinEquiv.symm colour with
  | .inl v,.inl x => left v x
  | .inr v,.inr y => right v y
  | _,_ => 0

/-- The merged shore weights at a left vertex are its left weights. -/
@[simp] theorem mergeShoreWeights_left
    (left : Fin leftCount → Fin l → K) (right : Fin rightCount → Fin r → K)
    (v : Fin leftCount) (x : Fin l) :
    mergeShoreWeights left right (Sum.inl v) (finSumFinEquiv (Sum.inl x)) = left v x := by
  simp [mergeShoreWeights]

/-- The merged shore weights at a right vertex are its right weights. -/
@[simp] theorem mergeShoreWeights_right
    (left : Fin leftCount → Fin l → K) (right : Fin rightCount → Fin r → K)
    (v : Fin rightCount) (y : Fin r) :
    mergeShoreWeights left right (Sum.inr v) (finSumFinEquiv (Sum.inr y)) = right v y := by
  simp [mergeShoreWeights]

namespace ResidueBoundaryGadget

variable {P : Presentation l r} {R : ResiduePalette P} {n : ℕ} {word : Fin n → Bool}

set_option backward.isDefEq.respectTransparency false in
/-- Arbitrary vertex weights combine with the typed pins by the
same exact sum in the occurrence and numbered presentations. -/
theorem occurrenceSum_eq_weightedRead (G : ResidueBoundaryGadget R word)
    (kernel : Fin l → Fin r → K)
    (left : Fin G.input.graph.val.leftVertices → Fin l → K)
    (right : Fin G.input.graph.val.rightVertices → Fin r → K)
    (pins : Fin n → Fin l ⊕ Fin r) :
    weightedPinnedGraphValue
      (toPlanarHomGraph (G.input.graph.val.toGraph (Classical.choose G.input.graph.property)))
      (symmetricBlock kernel) (fun v => sideSupportedWeight (shoreSide v) (mergeShoreWeights left right v))
      G.ports (finSumFinEquiv ∘ pins) = G.weightedRead kernel left right pins := by
  let base := G.input.graph.val.shoreOccurrence (Classical.choose G.input.graph.property)
  let rename : IncidenceEquiv base.graph base.graph := ⟨Equiv.refl _,Equiv.refl _,fun _ => rfl,fun _ => rfl⟩
  have read := base.weightedPinnedGraphValue_eq_numbered rename (fun _ => rfl) kernel
    (mergeShoreWeights left right) G.ports word G.typed pins
  have leftRead : base.leftWeight rename (mergeShoreWeights left right) = left := by
    funext v x
    exact mergeShoreWeights_left left right v x
  have rightRead : base.rightWeight rename (mergeShoreWeights left right) = right := by
    funext v y
    exact mergeShoreWeights_right left right v y
  have portRead : G.ports.trans rename.vertex.toEmbedding = G.ports := by
    apply Function.Embedding.ext
    intro i
    rfl
  refine read.trans ?_
  rw [leftRead,rightRead,portRead]
  rfl

/-- The ordinary fields of a numbered gadget provide its vertex
weights in the occurrence sum. -/
theorem occurrenceSum_eq_tensor (G : ResidueBoundaryGadget R word) (pins : Fin n → Fin l ⊕ Fin r) :
    weightedPinnedGraphValue
      (toPlanarHomGraph (G.input.graph.val.toGraph (Classical.choose G.input.graph.property)))
      (symmetricBlock P.block)
      (fun v => sideSupportedWeight (shoreSide v) (mergeShoreWeights
        (fun a => gradedProductTable P.leftFields (G.input.leftMarks a))
        (fun b => gradedProductTable P.rightFields (G.input.rightMarks b)) v))
      G.ports (finSumFinEquiv ∘ pins) = G.tensor pins := by
  rw [G.tensor_eq_weightedRead]
  exact G.occurrenceSum_eq_weightedRead _ _ _ _

end ResidueBoundaryGadget
end SymPlGH.TwoSorted
