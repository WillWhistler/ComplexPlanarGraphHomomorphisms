module

public import SymPlGH.Problem.TwoSorted.TwoSortedOrderedSwap
public import SymPlGH.Problem.TwoSorted.TwoSortedOrderedPins

/-!
# Tensor and finite rays under shore exchange

Shore exchange reindexes the exact pinned sum. It transports actual
nonzero tensor rays along the same bijection of colour assignments.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH
open scoped Classical BigOperators

variable {l r n : ℕ} {P : Presentation l r}

set_option backward.isDefEq.respectTransparency false in
/-- Swap the pin arrays with the marks and the block. -/
theorem FieldedInput.pinnedValue_swapShores (input : FieldedInput P)
    (leftPin : Fin input.graph.val.leftVertices → Option (Fin l))
    (rightPin : Fin input.graph.val.rightVertices → Option (Fin r)) :
    input.swapShores.pinnedValue rightPin leftPin = input.pinnedValue leftPin rightPin := by
  unfold FieldedInput.pinnedValue weightedEdgeTableValue
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun left _ => Finset.sum_congr rfl (fun right _ => ?_))
  simp only [FieldedInput.swapShores, Presentation.transpose]
  have edgeProduct :
      (∏ e : Fin input.graph.swapShores.val.edges.length, P.block
        (left ⟨(input.graph.swapShores.val.edges.get e).2, (Classical.choose input.graph.swapShores.property e).2⟩)
        (right ⟨(input.graph.swapShores.val.edges.get e).1, (Classical.choose input.graph.swapShores.property e).1⟩)) =
        ∏ e : Fin input.graph.val.edges.length, P.block
          (left ⟨(input.graph.val.edges.get e).1, (Classical.choose input.graph.property e).1⟩)
          (right ⟨(input.graph.val.edges.get e).2, (Classical.choose input.graph.property e).2⟩) := by
    symm
    apply Fintype.prod_equiv input.graph.val.swapShoresEdgeEquiv
    intro e
    congr 1
    · apply congrArg left
      apply Fin.ext
      exact (congrArg Prod.snd (input.graph.val.swapShores_get (input.graph.val.swapShoresEdgeEquiv e))).symm
    · apply congrArg right
      apply Fin.ext
      exact (congrArg Prod.fst (input.graph.val.swapShores_get (input.graph.val.swapShoresEdgeEquiv e))).symm
  rw [edgeProduct, mul_right_comm]
  rfl

private theorem portState_equiv {V V' C C' : Type} (p : Fin n ↪ V) (v : V ≃ V')
    (f : C → C') (x : Fin n → C) (a : V) :
    portState (p.trans v.toEmbedding) (f ∘ x) (v a) = (portState p x a).map f := by
  by_cases hit : ∃ i, p i = a
  · obtain ⟨i, rfl⟩ := hit
    change portState (p.trans v.toEmbedding) (f ∘ x) ((p.trans v.toEmbedding) i) = _
    exact (portState_atPort (p.trans v.toEmbedding) (f ∘ x) i).trans
      (congrArg (Option.map f) (portState_atPort p x i)).symm
  · have miss : ¬ ∃ i, (p.trans v.toEmbedding) i = v a := by
      rintro ⟨i, same⟩
      exact hit ⟨i, v.injective same⟩
    simp only [portState, dite_eq_right hit, dite_eq_right miss, Option.map_none]

namespace ResidueBoundaryGadget

variable {R : ResiduePalette P} {word reversed : Fin n → Bool}
  (G : ResidueBoundaryGadget R word) (flip : ∀ i, reversed i = !word i)

set_option backward.isDefEq.respectTransparency false in
/-- The ordered tensor is unchanged, including pins of the wrong
shore, once the colour names are exchanged with the vertex shores. -/
theorem swapShores_tensor (colour : Fin n → Fin l ⊕ Fin r) :
    (G.swapShores flip).tensor (Sum.swap ∘ colour) = G.tensor colour := by
  have matchTypes : (∀ i, shoreSide ((Sum.swap ∘ colour) i) = reversed i) ↔
      ∀ i, shoreSide (colour i) = word i := by
    simp only [Function.comp_apply, shoreSide_swap, flip]
    exact ⟨fun h i => Bool.not_injective (h i), fun h i => congrArg Bool.not (h i)⟩
  unfold tensor
  by_cases typed : ∀ i, shoreSide (colour i) = word i
  · rw [ite_eq_left (matchTypes.mpr typed), ite_eq_left typed]
    have pinRead (v : ShoreVertices G.input.graph.val) :
        portState (G.swapShores flip).ports (Sum.swap ∘ colour) v.swap =
          (portState G.ports colour v).map Sum.swap :=
      portState_equiv G.ports (Equiv.sumComm _ _) Sum.swap colour v
    have left (v : Fin G.input.graph.val.rightVertices) :
        (portState (G.swapShores flip).ports (Sum.swap ∘ colour) (.inl v)).bind leftState =
          (portState G.ports colour (.inr v)).bind rightState := by
      rw [show (Sum.inl v : ShoreVertices (G.swapShores flip).input.graph.val) = (Sum.inr v : ShoreVertices G.input.graph.val).swap from rfl,
        pinRead]
      rcases portState G.ports colour (.inr v) with _ | (a | b) <;> rfl
    have right (v : Fin G.input.graph.val.leftVertices) :
        (portState (G.swapShores flip).ports (Sum.swap ∘ colour) (.inr v)).bind rightState =
          (portState G.ports colour (.inl v)).bind leftState := by
      rw [show (Sum.inr v : ShoreVertices (G.swapShores flip).input.graph.val) = (Sum.inl v : ShoreVertices G.input.graph.val).swap from rfl,
        pinRead]
      rcases portState G.ports colour (.inl v) with _ | (a | b) <;> rfl
    simp only [left,right]
    exact G.input.pinnedValue_swapShores _ _
  · rw [ite_eq_right (mt matchTypes.mp typed), ite_eq_right typed]

/-- Relabel the argument of a tensor by exchanging the two shore tags. -/
def swapTensorLinear (P : Presentation l r) (n : ℕ) :
    ((Fin n → Fin l ⊕ Fin r) → P.field.K) →ₗ[P.field.K] ((Fin n → Fin r ⊕ Fin l) → P.field.K) where
  toFun f c := f (Sum.swap ∘ c)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Finiteness of actual marked rays survives the shore exchange. -/
theorem finite_rays_transpose (R : ResiduePalette P) (word reversed : Fin n → Bool)
    (flip : ∀ i, reversed i = !word i) (finite : (rays R word).Finite) :
    (rays R.transpose reversed).Finite := by
  let transport (ray : Submodule P.field.K ((Fin n → Fin l ⊕ Fin r) → P.field.K)) :
      Submodule P.field.K ((Fin n → Fin r ⊕ Fin l) → P.field.K) :=
    ray.map (swapTensorLinear P n)
  refine (finite.image transport).subset ?_
  rintro ray ⟨H, live, read⟩
  have back (i : Fin n) : word i = !reversed i := by rw [flip, Bool.not_not]
  let G : ResidueBoundaryGadget R word := H.swapShores back
  have tensors : swapTensorLinear P n G.tensor = H.tensor := by
    funext colour
    exact H.swapShores_tensor back colour
  have nonzero : G.tensor ≠ 0 := fun zero => live (by
    rw [← tensors, zero, map_zero]
    rfl)
  refine ⟨projectiveRay P.field.K G.tensor, ⟨G, nonzero, rfl⟩, ?_⟩
  change (projectiveRay P.field.K G.tensor).map (swapTensorLinear P n) = ray
  rw [projectiveRay_map, tensors]
  exact read

end ResidueBoundaryGadget
end SymPlGH.TwoSorted
