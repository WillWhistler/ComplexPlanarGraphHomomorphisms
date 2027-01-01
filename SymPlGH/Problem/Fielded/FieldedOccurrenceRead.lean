module

public import SymPlGH.Problem.Fielded.FieldedOccurrenceChart
public import SymPlGH.Problem.TwoSorted.TwoSortedNumberedOpenRead

/-! The exact marked sum can be read directly on the
addressed occurrence graph, at its transported boundary pins. -/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldedOccurrenceChart

open SymPlGH PlanarHom PlanarHom.MultiGraph
open scoped Classical

variable {l r n : ℕ} {P : Presentation l r}

/-- The literal field rows, with support on each vertex's declared shore. -/
def markedAddressWeight {V : Type} (shore : V → Bool)
    (left : V → List (Fin P.leftFields.length)) (right : V → List (Fin P.rightFields.length))
    (v : V) : Fin (l+r) → P.field.K :=
  sideSupportedWeight (shore v)
    (Sum.elim (gradedProductTable P.leftFields (left v))
      (gradedProductTable P.rightFields (right v)) ∘ finSumFinEquiv.symm)

variable {R : ResiduePalette P} {word : Fin n → Bool} (g : ResidueBoundaryGadget R word)
    {V E : Type} [Fintype V] [Fintype E] {G : MultiGraph V E}
    {shore : V → Bool} {left : V → List (Fin P.leftFields.length)} {right : V → List (Fin P.rightFields.length)}
    (C : FieldedOccurrenceChart g.input G shore left right)

/-- Read the addressed graph at the inherited boundary pins. -/
def weightedRead (pins : Fin n → Fin l ⊕ Fin r) : P.field.K :=
    weightedPinnedGraphValue G (symmetricBlock P.block) (markedAddressWeight shore left right)
      (C.incidence.vertex ∘ g.ports) (finSumFinEquiv ∘ pins)

/-- The graph's marked occurrence sum uses exactly the same
field, port pins, and edge occurrences as the native gadget. -/
theorem weightedRead_eq_tensor (pins : Fin n → Fin l ⊕ Fin r) :
    weightedRead g C pins = g.tensor pins := by
  unfold weightedRead
  have read := g.occurrenceSum_eq_tensor pins
  rw [weightedPinnedGraphValue_reindex C.incidence] at read
  refine Eq.trans ?_ read
  congr 1
  funext v x
  obtain ⟨v,rfl⟩ := C.incidence.vertex.surjective v
  obtain ⟨y,rfl⟩ := (finSumFinEquiv : Fin l ⊕ Fin r ≃ Fin (l+r)).surjective x
  have tag := C.tag v
  have leftWord := C.leftWord v
  have rightWord := C.rightWord v
  unfold Function.comp
  rw [Equiv.symm_apply_apply]
  unfold markedAddressWeight
  rw [tag]
  rcases v with v | v <;> rcases y with y | y
  · rw [show left (C.incidence.vertex (.inl v)) = g.input.leftMarks v from leftWord.symm]
    simp only [shoreSide,Sum.elim_inl,sideSupportedWeight,Function.comp_apply,Equiv.symm_apply_apply,
      mergeShoreWeights_left]
  · have wrong : ¬ TwinPhaseCompletionData.nativeColourTag
        (finSumFinEquiv (.inr y : Fin l ⊕ Fin r)) = boolShoreTag (shoreSide (.inl v : ShoreVertices g.input.graph.val)) := by
      rw [TwinPhaseCompletionData.nativeColourTag_finSumFinEquiv]
      exact (by decide : (1 : Fin 2) ≠ 0)
    exact (ite_eq_right wrong).trans (ite_eq_right wrong).symm
  · have wrong : ¬ TwinPhaseCompletionData.nativeColourTag
        (finSumFinEquiv (.inl y : Fin l ⊕ Fin r)) = boolShoreTag (shoreSide (.inr v : ShoreVertices g.input.graph.val)) := by
      rw [TwinPhaseCompletionData.nativeColourTag_finSumFinEquiv]
      exact (by decide : (0 : Fin 2) ≠ 1)
    exact (ite_eq_right wrong).trans (ite_eq_right wrong).symm
  · rw [show right (C.incidence.vertex (.inr v)) = g.input.rightMarks v from rightWord.symm]
    simp only [shoreSide,Sum.elim_inr,sideSupportedWeight,Function.comp_apply,Equiv.symm_apply_apply,
      mergeShoreWeights_right]

end SymPlGH.TwoSorted.FieldedOccurrenceChart
