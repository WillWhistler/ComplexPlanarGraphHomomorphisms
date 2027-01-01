module

public import SymPlGH.Problem.Marked.MarkedBoundaryCurrent
public import SymPlGH.Problem.TwoSorted.TwoSortedOrderedPins

/-!
# Reindex an actual ordered marked boundary

Reindexing carries pins by the inverse map and carries currents at
each newly named terminal. The ordered drawing is a physical premise.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Classical

/-- Reindexing the same distinct ports transports pins by the
inverse equivalence, including at sites without a pin. -/
theorem portState_reindexPorts {n m : ℕ} {V C : Type}
    (ports : Fin n ↪ V) (e : Fin m ≃ Fin n) (pins : Fin m → C) (v : V) :
    portState (e.toEmbedding.trans ports) pins v = portState ports (pins ∘ e.symm) v := by
  by_cases exposed : v ∈ Set.range ports
  · obtain ⟨i,rfl⟩ := exposed
    have hit := portState_atPort (e.toEmbedding.trans ports) pins (e.symm i)
    have port : (e.toEmbedding.trans ports) (e.symm i) = ports i := by
      simp only [Function.Embedding.trans_apply,Equiv.toEmbedding_apply,Equiv.apply_symm_apply]
    rw [port] at hit
    rw [hit,portState_atPort]
    rfl
  · have also : ¬ ∃ j, (e.toEmbedding.trans ports) j = v := by
      rintro ⟨j,rfl⟩
      exact exposed ⟨e j,rfl⟩
    have off : ¬ ∃ i, ports i = v := exposed
    simp only [portState,dite_eq_right also,dite_eq_right off]


namespace ResidueBoundaryGadget

variable {l r n m : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {word : Fin n → Bool} (G : ResidueBoundaryGadget R word)

/-- The gadget with its ports reindexed. -/
def reindexMarkedPorts (e : Fin m ≃ Fin n)
    (ordered : G.input.graph.HasOrderedBoundary (e.toEmbedding.trans G.ports)) :
    ResidueBoundaryGadget R (word ∘ e) where
  input := G.input
  ports := e.toEmbedding.trans G.ports
  typed := fun i => G.typed (e i)
  ordered := ordered
  legal := by
    have range : Set.range (e.toEmbedding.trans G.ports) = Set.range G.ports := by
      ext i
      constructor
      · rintro ⟨j,h⟩
        exact ⟨e j,h⟩
      · rintro ⟨j,h⟩
        exact ⟨e.symm j,by simpa only [Function.Embedding.trans_apply,Equiv.toEmbedding_apply,
          Equiv.apply_symm_apply] using h⟩
    exact range.symm ▸ G.legal

/-- Reindexing the marked ports by `e` gives the tensor read through `e⁻¹`. -/
theorem reindexMarkedPorts_tensor (e : Fin m ≃ Fin n)
    (ordered : G.input.graph.HasOrderedBoundary (e.toEmbedding.trans G.ports))
    (pins : Fin m → Fin l ⊕ Fin r) :
    (G.reindexMarkedPorts e ordered).tensor pins = G.tensor (pins ∘ e.symm) := by
  have fits : (∀ i, shoreSide (pins i) = (word ∘ e) i) ↔
      ∀ i, shoreSide ((pins ∘ e.symm) i) = word i := by
    constructor
    · intro h i
      simpa only [Function.comp_apply,Equiv.apply_symm_apply] using h (e.symm i)
    · intro h i
      simpa only [Function.comp_apply,Equiv.symm_apply_apply] using h (e i)
  by_cases typed : ∀ i, shoreSide ((pins ∘ e.symm) i) = word i
  · simp only [tensor,ite_eq_left (fits.mpr typed),ite_eq_left typed,reindexMarkedPorts,portState_reindexPorts]
  · simp only [tensor,ite_eq_right (mt fits.mp typed),ite_eq_right typed]

/-- Reindexing the marked ports by `e` gives the port current read through `e`. -/
@[simp] theorem reindexMarkedPorts_current (e : Fin m ≃ Fin n)
    (ordered : G.input.graph.HasOrderedBoundary (e.toEmbedding.trans G.ports)) (i : Fin m) :
    (G.reindexMarkedPorts e ordered).portCurrent i = G.portCurrent (e i) := rfl

/-- Reindex a parenthesized arity without a change of geometric order. -/
def castMarkedBoundary (same : m = n) : ResidueBoundaryGadget R (word ∘ Fin.cast same) :=
  G.reindexMarkedPorts (finCongr same) (by subst n; exact G.ordered)

/-- Casting the marked boundary keeps the tensor. -/
theorem castMarkedBoundary_tensor (same : m = n) (pins : Fin m → Fin l ⊕ Fin r) :
    (G.castMarkedBoundary same).tensor pins = G.tensor (pins ∘ Fin.cast same.symm) :=
  G.reindexMarkedPorts_tensor _ _ _

/-- Casting the marked boundary keeps the currents. -/
@[simp] theorem castMarkedBoundary_current (same : m = n) (i : Fin m) :
    (G.castMarkedBoundary same).portCurrent i = G.portCurrent (Fin.cast same i) := rfl

/-- Casting the marked word keeps the currents. -/
theorem castMarkedWord_current {w w' : Fin n → Bool} (same : w = w')
    (H : ResidueBoundaryGadget R w) (i : Fin n) :
    (same ▸ H : ResidueBoundaryGadget R w').portCurrent i = H.portCurrent i := by
  subst w'
  rfl

/-- Casting the marked word keeps the tensor. -/
theorem castMarkedWord_tensor {w w' : Fin n → Bool} (same : w = w')
    (H : ResidueBoundaryGadget R w) (pins : Fin n → Fin l ⊕ Fin r) :
    (same ▸ H : ResidueBoundaryGadget R w').tensor pins = H.tensor pins := by
  subst w'
  rfl

end ResidueBoundaryGadget
end SymPlGH.TwoSorted
