module

public import SymPlGH.Problem.Numbered.NumberedMarkedDisjointUnion

/-!
# Values and currents of a numbered marked union

No vertex is identified in the union. The pinned values multiply,
and the degree and mark weight at every exposed endpoint are its
original ones.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ResidueBoundaryGadget

open PlanarHom.MultiGraph
open PlanarCounting.Statement (toPlanarHomGraph)
open SymPlGH.TwoSorted.TwinPhaseCompletionData (boundaryVertexDegree)
open scoped Classical BigOperators

variable {a b l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    {u : Fin a → Bool} {v : Fin b → Bool}
    (G : ResidueBoundaryGadget R u) (H : ResidueBoundaryGadget R v)

private def markWeight (input : FieldedInput P) (v : ShoreVertices input.graph.val) : Fin (l+r) → P.field.K :=
  sideSupportedWeight (shoreSide v) (mergeShoreWeights
    (fun i => gradedProductTable P.leftFields (input.leftMarks i))
    (fun j => gradedProductTable P.rightFields (input.rightMarks j)) v)

private abbrev valueWeight {n : ℕ} {w : Fin n → Bool} (J : ResidueBoundaryGadget R w) :=
  markWeight J.input

private abbrev rename := G.input.graph.val.disjointUnionVertexEquiv H.input.graph.val

private theorem numbered_weight (p : G.OldVertex ⊕ H.OldVertex) :
    (G.numberedDisjoint H).valueWeight (rename G H p) =
      p.elim G.valueWeight H.valueWeight := by
  rcases p with (i | j) | (i | j)
  · change markWeight (G.input.disjointUnion H.input) (.inl (Fin.castAdd _ i)) = markWeight G.input (.inl i)
    funext c
    obtain ⟨c,rfl⟩ := (finSumFinEquiv : Fin l ⊕ Fin r ≃ Fin (l+r)).surjective c
    cases c <;> simp only [markWeight,sideSupportedWeight,shoreSide,mergeShoreWeights,Equiv.symm_apply_apply,
      FieldedInput.disjointUnion,Fin.addCases_left,Sum.elim_inl] <;> rfl
  · change markWeight (G.input.disjointUnion H.input) (.inr (Fin.castAdd _ j)) = markWeight G.input (.inr j)
    funext c
    obtain ⟨c,rfl⟩ := (finSumFinEquiv : Fin l ⊕ Fin r ≃ Fin (l+r)).surjective c
    cases c <;> simp only [markWeight,sideSupportedWeight,shoreSide,mergeShoreWeights,Equiv.symm_apply_apply,
      FieldedInput.disjointUnion,Fin.addCases_left,Sum.elim_inr] <;> rfl
  · change markWeight (G.input.disjointUnion H.input) (.inl (Fin.natAdd _ i)) = markWeight H.input (.inl i)
    funext c
    obtain ⟨c,rfl⟩ := (finSumFinEquiv : Fin l ⊕ Fin r ≃ Fin (l+r)).surjective c
    cases c <;> simp only [markWeight,sideSupportedWeight,shoreSide,mergeShoreWeights,Equiv.symm_apply_apply,
      FieldedInput.disjointUnion,Fin.addCases_right,Sum.elim_inl] <;> rfl
  · change markWeight (G.input.disjointUnion H.input) (.inr (Fin.natAdd _ j)) = markWeight H.input (.inr j)
    funext c
    obtain ⟨c,rfl⟩ := (finSumFinEquiv : Fin l ⊕ Fin r ≃ Fin (l+r)).surjective c
    cases c <;> simp only [markWeight,sideSupportedWeight,shoreSide,mergeShoreWeights,Equiv.symm_apply_apply,
      FieldedInput.disjointUnion,Fin.addCases_right,Sum.elim_inr] <;> rfl

private theorem componentValue
    {V W E F C K : Type} [Fintype V] [Fintype W] [Fintype E] [Fintype F] [Fintype C] [CommSemiring K]
    (A : PlanarHom.MultiGraph V E) (B : PlanarHom.MultiGraph W F) (kernel : C → C → K)
    (first : V → C → K) (second : W → C → K)
    (left : Fin a → V) (right : Fin b → W) (pins : Fin (a+b) → C) :
    weightedPinnedGraphValue (A.disjointUnion B) kernel (Sum.elim first second)
      (Fin.append (Sum.inl ∘ left) (Sum.inr ∘ right)) pins =
      weightedPinnedGraphValue A kernel first left (pins ∘ Fin.castAdd b) *
        weightedPinnedGraphValue B kernel second right (pins ∘ Fin.natAdd a) := by
  let leftTerm (x : V → C) := (∏ i, if x (left i) = pins (Fin.castAdd b i) then (1 : K) else 0) *
    (∏ v, first v (x v)) * ∏ e, kernel (x (A.src e)) (x (A.dst e))
  let rightTerm (y : W → C) := (∏ i, if y (right i) = pins (Fin.natAdd a i) then (1 : K) else 0) *
    (∏ w, second w (y w)) * ∏ f, kernel (y (B.src f)) (y (B.dst f))
  calc
    _ = ∑ p : (V → C) × (W → C), leftTerm p.1 * rightTerm p.2 := by
      unfold weightedPinnedGraphValue
      refine Finset.sum_equiv (Equiv.sumArrowEquivProdArrow V W C)
        (fun _ => by simp only [Finset.mem_univ]) ?_
      intro x _
      change _ = leftTerm (x ∘ Sum.inl) * rightTerm (x ∘ Sum.inr)
      rw [Fin.prod_univ_add]
      simp only [Fintype.prod_sum_type,PlanarHom.MultiGraph.disjointUnion,Sum.map_inl,Sum.map_inr,
        Fin.append_left,Fin.append_right,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,
        leftTerm,rightTerm]
      ac_rfl
    _ = _ := by
      change (∑ p : (V → C) × (W → C), leftTerm p.1 * rightTerm p.2) =
        (∑ x, leftTerm x) * ∑ y, rightTerm y
      rw [Fintype.sum_prod_type,Finset.sum_mul]
      simp only [Finset.mul_sum]

/-- The exact pinned value is the product at the two old words. -/
theorem numberedDisjoint_tensor (pins : Fin (a+b) → Fin l ⊕ Fin r) :
    (G.numberedDisjoint H).tensor pins =
      G.tensor (pins ∘ Fin.castAdd b) * H.tensor (pins ∘ Fin.natAdd a) := by
  let e := G.input.graph.val.disjointUnionIncidenceEquiv H.input.graph.val
    (Classical.choose G.input.graph.property) (Classical.choose H.input.graph.property)
  let ports := Fin.append (Sum.inl ∘ G.ports) (Sum.inr ∘ H.ports)
  have portRead : e.vertex ∘ ports = (G.numberedDisjoint H).ports := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Function.comp_apply,ports,Fin.append_left,numberedDisjoint]
      exact (G.numberedDisjointPorts_left H j).symm
    · simp only [Function.comp_apply,ports,Fin.append_right,numberedDisjoint]
      exact (G.numberedDisjointPorts_right H j).symm
  have weightRead : (Sum.elim G.valueWeight H.valueWeight) ∘ e.vertex.symm =
      (G.numberedDisjoint H).valueWeight := by
    funext i
    obtain ⟨p,rfl⟩ := e.vertex.surjective i
    simp only [Function.comp_apply,Equiv.symm_apply_apply]
    exact (G.numbered_weight H p).symm
  rw [← G.occurrenceSum_eq_tensor,← H.occurrenceSum_eq_tensor,
    ← (G.numberedDisjoint H).occurrenceSum_eq_tensor]
  change weightedPinnedGraphValue _ (symmetricBlock P.block)
      (G.numberedDisjoint H).valueWeight (G.numberedDisjoint H).ports (finSumFinEquiv ∘ pins) =
    weightedPinnedGraphValue _ (symmetricBlock P.block) G.valueWeight G.ports
        ((finSumFinEquiv ∘ pins) ∘ Fin.castAdd b) *
      weightedPinnedGraphValue _ (symmetricBlock P.block) H.valueWeight H.ports
        ((finSumFinEquiv ∘ pins) ∘ Fin.natAdd a)
  have renumbered := weightedPinnedGraphValue_reindex e (symmetricBlock P.block)
    (Sum.elim G.valueWeight H.valueWeight) ports (finSumFinEquiv ∘ pins)
  rw [weightRead,portRead] at renumbered
  exact renumbered.symm.trans (componentValue _ _ _ _ _ G.ports H.ports _)

/-- The first ports of a numbered disjoint union carry the currents of the first gadget. -/
theorem numberedDisjoint_current_left (i : Fin a) :
    (G.numberedDisjoint H).portCurrent (Fin.castAdd b i) = G.portCurrent i := by
  change R.vertexCurrent (G.input.disjointUnion H.input) (G.numberedDisjointPorts H (Fin.castAdd b i)) =
    R.vertexCurrent G.input (G.ports i)
  rw [numberedDisjointPorts_left]
  rcases atPort : G.ports i with j | j
  · change R.currentAt ((G.input.graph.val.disjointUnion H.input.graph.val).leftDegree (Fin.castAdd _ j))
      ((Fin.addCases (motive := fun _ => List (Fin P.leftFields.length)) G.input.leftMarks H.input.leftMarks) (Fin.castAdd _ j)) [] =
        R.currentAt (G.input.graph.val.leftDegree j) (G.input.leftMarks j) []
    rw [GraphCode.disjointUnion_leftDegree_inl,Fin.addCases_left]
  · change R.currentAt ((G.input.graph.val.disjointUnion H.input.graph.val).rightDegree (Fin.castAdd _ j))
      [] ((Fin.addCases (motive := fun _ => List (Fin P.rightFields.length)) G.input.rightMarks H.input.rightMarks) (Fin.castAdd _ j)) =
        R.currentAt (G.input.graph.val.rightDegree j) [] (G.input.rightMarks j)
    rw [GraphCode.disjointUnion_rightDegree_inl,Fin.addCases_left]

/-- The last ports of a numbered disjoint union carry the currents of the second gadget. -/
theorem numberedDisjoint_current_right (i : Fin b) :
    (G.numberedDisjoint H).portCurrent (Fin.natAdd a i) = H.portCurrent i := by
  change R.vertexCurrent (G.input.disjointUnion H.input) (G.numberedDisjointPorts H (Fin.natAdd a i)) =
    R.vertexCurrent H.input (H.ports i)
  rw [numberedDisjointPorts_right]
  rcases atPort : H.ports i with j | j
  · change R.currentAt ((G.input.graph.val.disjointUnion H.input.graph.val).leftDegree (Fin.natAdd _ j))
      ((Fin.addCases (motive := fun _ => List (Fin P.leftFields.length)) G.input.leftMarks H.input.leftMarks) (Fin.natAdd _ j)) [] =
        R.currentAt (H.input.graph.val.leftDegree j) (H.input.leftMarks j) []
    rw [GraphCode.disjointUnion_leftDegree_inr _ _ (Classical.choose G.input.graph.property),Fin.addCases_right]
  · change R.currentAt ((G.input.graph.val.disjointUnion H.input.graph.val).rightDegree (Fin.natAdd _ j))
      [] ((Fin.addCases (motive := fun _ => List (Fin P.rightFields.length)) G.input.rightMarks H.input.rightMarks) (Fin.natAdd _ j)) =
        R.currentAt (H.input.graph.val.rightDegree j) [] (H.input.rightMarks j)
    rw [GraphCode.disjointUnion_rightDegree_inr _ _ (Classical.choose G.input.graph.property),Fin.addCases_right]

end SymPlGH.TwoSorted.ResidueBoundaryGadget
