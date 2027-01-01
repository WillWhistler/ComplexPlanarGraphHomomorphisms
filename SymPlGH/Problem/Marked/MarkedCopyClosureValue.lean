module

public import SymPlGH.Problem.Marked.MarkedCopyClosure
public import SymPlGH.Problem.Marked.MarkedCopyGatheringValue

/-!
# Close and sum the marked COPY root

The retained prefix stays pinned. The common colour of the
gathered interval becomes one summation index.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom.MultiGraph
open scoped Classical BigOperators

private theorem weightedPinnedGraphValue_sum_last
    {n : ℕ} {V E C K : Type} [Fintype V] [Fintype E] [Fintype C] [CommSemiring K]
    (G : PlanarHom.MultiGraph V E) (kernel : C → C → K) (weights : V → C → K)
    (ports : Fin (n+1) → V) (pins : Fin n → C) :
    weightedPinnedGraphValue G kernel weights (ports ∘ Fin.castAdd 1) pins =
      ∑ c : C, weightedPinnedGraphValue G kernel weights ports (Fin.append pins (fun _ => c)) := by
  unfold weightedPinnedGraphValue
  rw [Finset.sum_comm]
  apply Finset.sum_congr (by ext; simp)
  intro f _
  have last : Fin.natAdd n (0 : Fin 1) = Fin.last n := rfl
  have read (c : C) :
      (∏ i, if f (ports i) = Fin.append pins (fun _ => c) i then (1 : K) else 0) =
        (∏ i : Fin n, if f (ports (Fin.castAdd 1 i)) = pins i then (1 : K) else 0) *
          if f (ports (Fin.last n)) = c then 1 else 0 := by
    simp only [Fin.prod_univ_add,Fin.prod_univ_one,Fin.append_left,Fin.append_right,last]
  simp only [read,Function.comp_apply]
  rw [Finset.sum_eq_single (f (ports (Fin.last n)))]
  · simp
  · intro c _ ne
    simp only [ite_eq_right ne.symm,mul_zero,zero_mul]
  · simp

namespace TwoSorted.ResidueBoundaryGadget

open PlanarCounting.Statement (toPlanarHomGraph)

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}

/-- Forgetting the last marked port sums the tensor over that port. -/
theorem forgetLastMarkedPort_tensor {word : Fin (a+1) → Bool} (H : ResidueBoundaryGadget R word)
    (balanced : H.LastMarkedPortBalanced) (pins : Fin a → Fin l ⊕ Fin r) :
    (H.forgetLastMarkedPort balanced).tensor pins = ∑ c : Fin l ⊕ Fin r,
      H.tensor (Fin.append pins (fun _ => c)) := by
  let Q := H.forgetLastMarkedPort balanced
  let graph := toPlanarHomGraph (H.input.graph.val.toGraph (Classical.choose H.input.graph.property))
  let weights := fun v => sideSupportedWeight (shoreSide v) (mergeShoreWeights
    (fun i => gradedProductTable P.leftFields (H.input.leftMarks i))
    (fun j => gradedProductTable P.rightFields (H.input.rightMarks j)) v)
  rw [← Q.occurrenceSum_eq_tensor]
  change weightedPinnedGraphValue graph (symmetricBlock P.block) weights
    (H.ports ∘ Fin.castAdd 1) (finSumFinEquiv ∘ pins) = _
  rw [weightedPinnedGraphValue_sum_last]
  apply Fintype.sum_equiv (finSumFinEquiv : Fin l ⊕ Fin r ≃ Fin (l+r)).symm
  intro c
  have read : Fin.append (finSumFinEquiv ∘ pins) (fun _ : Fin 1 => c) =
      finSumFinEquiv ∘ Fin.append pins (fun _ => finSumFinEquiv.symm c) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp only [Fin.append_left,Fin.append_right,Function.comp_apply,Equiv.apply_symm_apply]
  rw [read]
  exact H.occurrenceSum_eq_tensor _

private theorem copy_tensor_word_eq {n : ℕ} {w w' : Fin n → Bool} (e : w = w')
    (H : ResidueBoundaryGadget R w) : (e ▸ H : ResidueBoundaryGadget R w').tensor = H.tensor := by
  subst w'
  rfl

/-- The closed controller sums the common colour, preserving the
old exposed positions and all neutral marked incidences. -/
theorem closeMarkedCopy_tensor {u : Fin (a+(b+1)) → Bool} (G : ResidueBoundaryGadget R u)
    (side : Bool) (typedTail : ∀ j : Fin (b+1), u (Fin.natAdd a j) = side)
    (neutral : G.CopyGatherNeutral side) (pins : Fin a → Fin l ⊕ Fin r) :
    (G.closeMarkedCopy side typedTail neutral).tensor pins =
      ∑ colour : Fin l ⊕ Fin r, G.tensor (Fin.append pins (fun _ => colour)) := by
  rw [closeMarkedCopy,copy_tensor_word_eq,forgetLastMarkedPort_tensor]
  apply Finset.sum_congr rfl
  intro c _
  rw [gatherMarkedCopy_tensor]
  congr 1
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [copyGatherPins,Fin.append_left,Function.comp_apply]
  · have last : Fin.last a = Fin.natAdd a (0 : Fin 1) := rfl
    simp only [copyGatherPins,Fin.append_right,last]

end TwoSorted.ResidueBoundaryGadget

end SymPlGH
