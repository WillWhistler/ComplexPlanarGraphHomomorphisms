module

public import SymPlGH.Problem.Fielded.FieldedOccurrenceRead
public import SymPlGH.Problem.Marked.MarkedBinaryStrip
public import SymPlGH.Problem.TypedBinaryCompositionValue

/-!
# The exact fielded value of a named strip

Pin both literal terminals. Their two field words appear
once, and only the private vertices are summed inside the
two-terminal interaction.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ResidueBoundaryGadget

open PlanarHom PlanarHom.MultiGraph PlanarHom.TwoTerminal
open scoped Classical BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {word : Fin 2 → Bool}
    (W : ResidueBoundaryGadget R word)

/-- The marked address weight of a named strip. -/
abbrev namedStripWeight := FieldedOccurrenceChart.markedAddressWeight W.stripSide W.stripLeftRows W.stripRightRows

private def stripFieldedChart :
    FieldedOccurrenceChart W.input W.stripGraph W.stripSide W.stripLeftRows W.stripRightRows :=
  (FieldedOccurrenceChart.refl W.input).move W.stripIncidence.symm
    (fun v => congrArg shoreSide (W.stripVertex.apply_symm_apply v))
    (fun v => congrArg (leftFieldWord W.input) (W.stripVertex.apply_symm_apply v))
    (fun v => congrArg (rightFieldWord W.input) (W.stripVertex.apply_symm_apply v))

private theorem pinned_namedStrip (pins : Fin 2 → Fin l ⊕ Fin r) :
    weightedPinnedGraphValue W.stripGraph (symmetricBlock P.block) W.namedStripWeight
      (binaryStripPorts W.StripPrivate) (finSumFinEquiv ∘ pins) = W.tensor pins := by
  have pinAt : W.stripFieldedChart.incidence.vertex ∘ W.ports = binaryStripPorts W.StripPrivate := by
    funext i
    change W.stripVertex.symm (W.ports i) = _
    rw [← W.stripVertex_port i,Equiv.symm_apply_apply]
  have read := FieldedOccurrenceChart.weightedRead_eq_tensor W (W.stripFieldedChart) pins
  unfold FieldedOccurrenceChart.weightedRead at read
  rwa [pinAt] at read

set_option backward.isDefEq.respectTransparency false in
/-- A real strip's endpoint weights and private-vertex sum
are exactly its native ordered marked tensor. -/
theorem tensor_namedStrip (pins : Fin 2 → Fin l ⊕ Fin r) :
    W.tensor pins =
      (W.namedStripWeight (.inl false) (finSumFinEquiv (pins 0)) *
        W.namedStripWeight (.inl true) (finSumFinEquiv (pins 1))) *
        weightedBinaryInteraction W.stripGraph (fun v => W.namedStripWeight (.inr v))
          (Matrix.of (symmetricBlock P.block)) (finSumFinEquiv (pins 0)) (finSumFinEquiv (pins 1)) := by
  rw [← W.pinned_namedStrip pins]
  let x := finSumFinEquiv (pins 0)
  let y := finSumFinEquiv (pins 1)
  let picked (side : Bool) := if side then y else x
  have selected (a : Bool → Fin (l+r)) :
      (if a false = x then (1 : P.field.K) else 0) * (if a true = y then 1 else 0) =
        if a = picked then 1 else 0 := by
    have same : a = picked ↔ a false = x ∧ a true = y := by
      constructor
      · rintro rfl
        exact ⟨rfl,rfl⟩
      · rintro ⟨first,last⟩
        funext b
        cases b <;> assumption
    by_cases first : a false = x <;> by_cases last : a true = y <;> simp [same,first,last]
  have all (a : Bool → Fin (l+r)) (b : W.StripPrivate → Fin (l+r)) :
      (∏ i : Fin 2, @ite P.field.K
        (Sum.elim a b (binaryStripPorts W.StripPrivate i) = (finSumFinEquiv ∘ pins) i)
        (Classical.propDecidable _) 1 0) = if a = picked then 1 else 0 := by
    rw [Fin.prod_univ_two]
    change (@ite P.field.K (a false = x) (Classical.propDecidable _) 1 0) *
      (@ite P.field.K (a true = y) (Classical.propDecidable _) 1 0) = _
    exact (congrArg₂ (· * ·)
      (by by_cases same : a false = x <;> simp [same])
      (by by_cases same : a true = y <;> simp [same])).trans (selected a)
  unfold weightedPinnedGraphValue
  let term (a : Bool → Fin (l+r)) (b : W.StripPrivate → Fin (l+r)) :=
    (∏ v, W.namedStripWeight v (Sum.elim a b v)) *
      ∏ e, symmetricBlock P.block (Sum.elim a b (W.stripGraph.src e)) (Sum.elim a b (W.stripGraph.dst e))
  have specialize (a : Bool → Fin (l+r)) (b : W.StripPrivate → Fin (l+r)) :
      ((∏ i : Fin 2, @ite P.field.K
          (Sum.elim a b (binaryStripPorts W.StripPrivate i) = (finSumFinEquiv ∘ pins) i)
          (Classical.propDecidable _) 1 0) *
          ∏ v, W.namedStripWeight v (Sum.elim a b v)) *
        (∏ e, symmetricBlock P.block (Sum.elim a b (W.stripGraph.src e)) (Sum.elim a b (W.stripGraph.dst e))) =
      (if a = picked then 1 else 0) * term a b := by
    rw [mul_assoc,all]
  let addresses := Equiv.sumArrowEquivProdArrow Bool W.StripPrivate (Fin (l+r))
  calc
    _ = ∑ p : (Bool → Fin (l+r)) × (W.StripPrivate → Fin (l+r)),
        (if p.1 = picked then 1 else 0) * term p.1 p.2 := by
      refine Finset.sum_equiv addresses (fun _ => by simp only [Finset.mem_univ]) ?_
      intro a _
      obtain ⟨⟨b,c⟩,rfl⟩ := addresses.symm.surjective a
      rw [Equiv.apply_symm_apply]
      exact specialize b c
    _ = _ := by
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single picked]
      · simp only [ite_true,one_mul,term,Fintype.prod_sum_type,Fintype.prod_bool,Sum.elim_inl,Sum.elim_inr]
        unfold weightedBinaryInteraction
        rw [Finset.mul_sum]
        refine Finset.sum_equiv (Equiv.refl _) (fun _ => by simp only [Finset.mem_univ]) ?_
        intro a _
        have same : Sum.elim picked a = extend x y a := by
          funext v
          rcases v with (_|_) | v <;> rfl
        rw [same]
        change _ * _ * _ = _
        simp only [picked,ite_true,Bool.false_eq_true,ite_false,Matrix.of_apply]
        ac_rfl
      · intro a _ other
        simp [other]
      · simp

end SymPlGH.TwoSorted.ResidueBoundaryGadget
