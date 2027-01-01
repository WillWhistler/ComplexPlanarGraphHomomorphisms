module

public import SymPlGH.Problem.Native.NativeNeutralBoundarySeal
public import SymPlGH.Problem.TwoSorted.TwoSortedOrderedPins
public import SymPlGH.Problem.TwoSorted.TwoSortedUnaryWedge

/-!
# Closing a neutral one-port marked tensor

Sealing a neutral port forgets its pin. Equivalently, sum its
ordered tensor over the colours on its original shore.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.TwoSorted.UnmarkedUnary (Colour)
open scoped Classical BigOperators

private theorem prod_pinnedAt {V X F K : Type} [Fintype V] [DecidableEq V] [DecidableEq X] [CommSemiring K]
    (read : F → X → K) (marks : V → List F) (a : V → X) (v : V) (x : X) :
    (∏ j, pinnedMarkWeight read (marks j) (if j = v then some x else none) (a j)) =
      if a v = x then ∏ j, pinnedMarkWeight read (marks j) none (a j) else 0 := by
  by_cases same : a v = x
  · rw [ite_eq_left same]
    apply Finset.prod_congr rfl
    intro j _
    by_cases atRoot : j = v
    · subst j
      simp [pinnedMarkWeight,same]
    · rw [ite_eq_right atRoot]
  · rw [ite_eq_right same]
    apply Finset.prod_eq_zero (Finset.mem_univ v)
    simp [pinnedMarkWeight,same]

variable {l r : ℕ} {P : Presentation l r} (input : FieldedInput P)

private theorem forget_leftPin (v : Fin input.graph.val.leftVertices) :
    (∑ x : Fin l, input.pinnedValue (fun j => if j = v then some x else none) (fun _ => none)) =
      input.pinnedValue (fun _ => none) (fun _ => none) := by
  unfold FieldedInput.pinnedValue weightedEdgeTableValue
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  simp only [prod_pinnedAt,mul_ite,ite_mul,zero_mul,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

private theorem forget_rightPin (v : Fin input.graph.val.rightVertices) :
    (∑ x : Fin r, input.pinnedValue (fun _ => none) (fun j => if j = v then some x else none)) =
      input.pinnedValue (fun _ => none) (fun _ => none) := by
  unfold FieldedInput.pinnedValue weightedEdgeTableValue
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  simp only [prod_pinnedAt,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

variable {R : ResiduePalette P} (side : Bool)
    (G : ResidueBoundaryGadget R (fun _ : Fin 1 => side))

private theorem portState_single {A C : Type} [DecidableEq A] (port : Fin 1 ↪ A) (x : C) (v : A) :
    portState port (fun _ => x) v = if v = port 0 then some x else none := by
  by_cases hit : v = port 0
  · subst v
    rw [ite_eq_left rfl,portState_atPort]
  · have absent : ¬ ∃ i, port i = v := by
      rintro ⟨i,reach⟩
      exact hit (reach.symm.trans (congrArg port (Fin.eq_zero i)))
    rw [ite_eq_right hit,portState,dite_eq_right absent]

private def leftColour : Fin l ≃ Colour l r false where
  toFun x := ⟨.inl x,rfl⟩
  invFun a := match a.val,a.property with
    | .inl x,_ => x
    | .inr _,bad => (Bool.false_ne_true bad.symm).elim
  left_inv _ := rfl
  right_inv := by rintro ⟨(x | x),h⟩ <;> first | rfl | cases h

private def rightColour : Fin r ≃ Colour l r true where
  toFun x := ⟨.inr x,rfl⟩
  invFun a := match a.val,a.property with
    | .inl _,bad => (Bool.false_ne_true bad).elim
    | .inr x,_ => x
  left_inv _ := rfl
  right_inv := by rintro ⟨(x | x),h⟩ <;> first | rfl | cases h

/-- The actual nullary table obtained by sealing a neutral port. -/
theorem ResidueBoundaryGadget.sealNeutralBoundary_sum
    (neutral : ∀ i, R.CurrentNeutral side (G.portCurrent i)) (pins : Fin 0 → Fin l ⊕ Fin r) :
    (G.sealNeutralBoundary neutral).tensor pins =
      ∑ x : Colour l r side, G.tensor (fun _ => x.val) := by
  rw [sealNeutralBoundary_tensor]
  cases side
  · rw [← (leftColour (l := l) (r := r)).sum_comp (fun x => G.tensor (fun _ => x.val))]
    rcases placement : G.ports 0 with v | v
    · refine (forget_leftPin G.input v).symm.trans ?_
      apply Finset.sum_congr rfl
      intro x _
      change _ = G.tensor (fun _ => .inl x)
      rw [G.tensor_eq_boundaryPins _ (fun _ => rfl)]
      have lp : boundaryLeftPin G.ports (fun _ => (Sum.inl x : Fin l ⊕ Fin r)) =
          fun j => if j = v then some x else none := by
        funext j
        simp [boundaryLeftPin,portState_single,placement,leftState]
        split <;> rfl
      have rp : boundaryRightPin G.ports (fun _ => (Sum.inl x : Fin l ⊕ Fin r)) = fun _ => none := by
        funext j
        simp [boundaryRightPin,portState_single,placement]
      rw [lp,rp]
    · have typed := G.typed 0
      rw [placement] at typed
      cases typed
  · rw [← (rightColour (l := l) (r := r)).sum_comp (fun x => G.tensor (fun _ => x.val))]
    rcases placement : G.ports 0 with v | v
    · have typed := G.typed 0
      rw [placement] at typed
      cases typed
    · refine (forget_rightPin G.input v).symm.trans ?_
      apply Finset.sum_congr rfl
      intro x _
      change _ = G.tensor (fun _ => .inr x)
      rw [G.tensor_eq_boundaryPins _ (fun _ => rfl)]
      have lp : boundaryLeftPin G.ports (fun _ => (Sum.inr x : Fin l ⊕ Fin r)) = fun _ => none := by
        funext j
        simp [boundaryLeftPin,portState_single,placement]
      have rp : boundaryRightPin G.ports (fun _ => (Sum.inr x : Fin l ⊕ Fin r)) =
          fun j => if j = v then some x else none := by
        funext j
        simp [boundaryRightPin,portState_single,placement,rightState]
        split <;> rfl
      rw [lp,rp]

end SymPlGH.TwoSorted
