module

public import SymPlGH.Problem.Marked.MarkedBinaryParallel
public import SymPlGH.Problem.TypedBinaryCompositionValue

/-!
# Positive powers of marked residue binaries

Pinning the two shared terminal colours splits a parallel sum into
its independent private sums. The terminal words concatenate and
therefore multiply at those same pinned colours.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom PlanarHom.MultiGraph PlanarHom.TwoTerminal
open scoped Classical BigOperators Matrix

private theorem weightedPinnedGraphValue_binaryStrip {V E C K : Type}
    [Fintype V] [Fintype E] [Fintype C] [Field K]
    (G : TwoTerminal V E) (M : Matrix C C K) (weight : Bool ⊕ V → C → K) (pins : Fin 2 → C) :
    weightedPinnedGraphValue G M weight (binaryStripPorts V) pins =
      (∏ i, weight (binaryStripPorts V i) (pins i)) *
        weightedBinaryInteraction G (fun v => weight (.inr v)) M (pins 0) (pins 1) := by
  let chosen (b : Bool) := pins (finTwoEquiv.symm b)
  have pin (t : Bool → C) :
      (∏ i : Fin 2, if t (finTwoEquiv i) = pins i then (1 : K) else 0) = if t = chosen then 1 else 0 := by
    rw [Fintype.prod_ite_zero]
    simp only [Finset.prod_const_one]
    congr 1
    apply propext
    constructor
    · intro exactPins
      funext b
      simpa only [chosen, Equiv.apply_symm_apply] using exactPins (finTwoEquiv.symm b)
    · intro equal i
      simp [equal, chosen]
  have pinAt (i : Fin 2) (t : Bool → C) (a : V → C) :
      Sum.elim t a (binaryStripPorts V i) = t (finTwoEquiv i) := rfl
  unfold weightedPinnedGraphValue
  rw [sum_colorings_sum]
  simp only [pinAt, pin, mul_assoc]
  rw [Finset.sum_eq_single chosen]
  · have fixed (a : V → C) : Sum.elim chosen a = extend (pins 0) (pins 1) a := by
      funext v
      rcases v with b | v
      · cases b <;> rfl
      · rfl
    have portProd : (∏ b : Bool, weight (.inl b) (chosen b)) = ∏ i, weight (binaryStripPorts V i) (pins i) := by
      apply Fintype.prod_equiv finTwoEquiv.symm
      intro b
      change weight (.inl b) (chosen b) = weight (.inl (finTwoEquiv (finTwoEquiv.symm b))) (chosen b)
      rw [Equiv.apply_symm_apply]
    simp only [ite_true, one_mul, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, portProd]
    simp only [fixed, weightedBinaryInteraction, Finset.mul_sum, mul_assoc]
  · intro t _ ne
    simp [ne]
  · simp

namespace ResidueBoundaryGadget

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {word : Fin 2 → Bool}
  (G H : ResidueBoundaryGadget R word)

private def wordWeight {V : Type} (left : V → List (Fin P.leftFields.length))
    (right : V → List (Fin P.rightFields.length)) (v : V) (x : Fin (l+r)) : P.field.K :=
  Sum.elim (gradedProductTable P.leftFields (left v))
    (gradedProductTable P.rightFields (right v)) (finSumFinEquiv.symm x)

private def stripWeight (v : Bool ⊕ G.StripPrivate) : Fin (l+r) → P.field.K :=
  sideSupportedWeight (G.stripSide v) (wordWeight G.stripLeftRows G.stripRightRows v)

private theorem stripGraph_tensor (pins : Fin 2 → Fin l ⊕ Fin r) :
    weightedPinnedGraphValue G.stripGraph (symmetricBlock P.block) G.stripWeight
      (binaryStripPorts _) (finSumFinEquiv ∘ pins) = G.tensor pins := by
  have read := G.occurrenceSum_eq_tensor pins
  rw [weightedPinnedGraphValue_reindex G.stripIncidence.symm] at read
  have weights : (fun v => sideSupportedWeight (shoreSide v) (mergeShoreWeights
        (fun a => gradedProductTable P.leftFields (G.input.leftMarks a))
        (fun b => gradedProductTable P.rightFields (G.input.rightMarks b)) v)) ∘
        G.stripIncidence.symm.vertex.symm = G.stripWeight := by
    funext v x
    obtain ⟨c, rfl⟩ := finSumFinEquiv.surjective x
    rcases atVertex : G.stripVertex v with a | a <;> rcases c with c | c
    all_goals
      change sideSupportedWeight (shoreSide (G.stripVertex v)) (mergeShoreWeights
        (fun a => gradedProductTable P.leftFields (G.input.leftMarks a))
        (fun b => gradedProductTable P.rightFields (G.input.rightMarks b)) (G.stripVertex v)) _ = _
      simp only [stripWeight, stripSide, sideSupportedWeight, stripLeftRows, stripRightRows, atVertex,
        mergeShoreWeights, wordWeight, Equiv.symm_apply_apply, shoreSide, boolShoreTag,
        TwinPhaseCompletionData.nativeColourTag_finSumFinEquiv, Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true, Fin.zero_ne_one,
        show (1 : Fin 2) ≠ 0 from Ne.symm Fin.zero_ne_one, ite_false, ite_true]
  have ports : G.stripIncidence.symm.vertex ∘ G.ports = binaryStripPorts _ := by
    funext i
    change G.stripVertex.symm (G.ports i) = binaryStripPorts _ i
    rw [← G.stripVertex_port i, Equiv.symm_apply_apply]
  rw [weights, ports] at read
  exact read

private def parallelWeight (v : Bool ⊕ G.ParallelPrivate H) : Fin (l+r) → P.field.K :=
  sideSupportedWeight ((G.parallelOccurrence H).side v)
    (wordWeight (G.parallelLeftRows H) (G.parallelRightRows H) v)

set_option backward.isDefEq.respectTransparency false in
private theorem parallelOccurrence_tensor (pins : Fin 2 → Fin l ⊕ Fin r) :
    weightedPinnedGraphValue (G.parallelOccurrence H).graph (symmetricBlock P.block)
      (G.parallelWeight H) (binaryStripPorts _) (finSumFinEquiv ∘ pins) = (G.joinParallel H).tensor pins := by
  let O := G.parallelOccurrence H
  let J := G.joinParallel H
  let W := wordWeight (G.parallelLeftRows H) (G.parallelRightRows H)
  have left : O.leftWeight O.numbering W = fun v => gradedProductTable P.leftFields (J.input.leftMarks v) := by
    funext v x
    change W (O.vertexNumber.symm (.inl v)) (finSumFinEquiv (.inl x)) = _
    simp only [W,wordWeight,Equiv.symm_apply_apply,Sum.elim_inl]
    rfl
  have right : O.rightWeight O.numbering W = fun v => gradedProductTable P.rightFields (J.input.rightMarks v) := by
    funext v y
    change W (O.vertexNumber.symm (.inr v)) (finSumFinEquiv (.inr y)) = _
    simp only [W,wordWeight,Equiv.symm_apply_apply,Sum.elim_inr]
    rfl
  have read := O.weightedPinnedGraphValue_eq_numbered O.numbering O.vertexNumber_side P.block
    W (binaryStripPorts _) word (G.parallelOccurrence_port H) pins
  rw [left, right] at read
  rw [J.tensor_eq_weightedRead]
  exact read

private theorem parallelWeight_port (i : Fin 2) (x : Fin (l+r)) :
    G.parallelWeight H (binaryStripPorts _ i) x =
      G.stripWeight (binaryStripPorts _ i) x * H.stripWeight (binaryStripPorts _ i) x := by
  change sideSupportedWeight ((G.parallelOccurrence H).side (binaryStripPorts _ i))
    (wordWeight (G.parallelLeftRows H) (G.parallelRightRows H) (binaryStripPorts _ i)) x = _
  simp only [parallelOccurrence_port, stripWeight, stripSide_port, sideSupportedWeight]
  split
  · change wordWeight (G.parallelLeftRows H) (G.parallelRightRows H) (.inl (finTwoEquiv i)) x =
      wordWeight G.stripLeftRows G.stripRightRows (.inl (finTwoEquiv i)) x *
        wordWeight H.stripLeftRows H.stripRightRows (.inl (finTwoEquiv i)) x
    simp only [wordWeight, parallelLeftRows_port, parallelRightRows_port, gradedProductTable_append]
    cases finSumFinEquiv.symm x <;> rfl
  · exact (zero_mul _).symm

/-- The actual join multiplies the two complete marked tensors. -/
theorem joinParallel_tensor (pins : Fin 2 → Fin l ⊕ Fin r) :
    (G.joinParallel H).tensor pins = G.tensor pins * H.tensor pins := by
  rw [← parallelOccurrence_tensor, ← G.stripGraph_tensor, ← H.stripGraph_tensor]
  let M : Matrix (Fin (l+r)) (Fin (l+r)) P.field.K := symmetricBlock P.block
  let p := finSumFinEquiv ∘ pins
  change weightedPinnedGraphValue (G.stripGraph.parallel H.stripGraph) M _ _ p =
    weightedPinnedGraphValue G.stripGraph M _ _ p * weightedPinnedGraphValue H.stripGraph M _ _ p
  rw [weightedPinnedGraphValue_binaryStrip _ M _ p, weightedPinnedGraphValue_binaryStrip _ M _ p,
    weightedPinnedGraphValue_binaryStrip _ M _ p]
  have privateWeights : (fun i => G.parallelWeight H (.inr i)) =
      Sum.elim (fun v => G.stripWeight (.inr v)) (fun v => H.stripWeight (.inr v)) := by
    funext i x
    rcases i with v | v <;> rfl
  rw [privateWeights, weightedBinaryInteraction_parallel]
  simp only [parallelWeight_port, Finset.prod_mul_distrib]
  ring

/-- Every positive pointwise power uses only actual marked parallel
copies in the same palette and with the same ordered boundary. -/
theorem exists_tensor_power (k : ℕ) : ∃ J : ResidueBoundaryGadget R word,
    ∀ pins, J.tensor pins = G.tensor pins ^ (k + 1) := by
  induction k with
  | zero => exact ⟨G, fun pins => (pow_one (G.tensor pins)).symm⟩
  | succ k ih =>
    obtain ⟨J, read⟩ := ih
    refine ⟨J.joinParallel G, fun pins => ?_⟩
    rw [joinParallel_tensor, read]
    exact (pow_succ (G.tensor pins) (k + 1)).symm

end ResidueBoundaryGadget
end SymPlGH.TwoSorted
