module

public import SymPlGH.Problem.Spectator.SpectatorPhysicalRead
public import SymPlGH.Problem.TwoSorted.TwoSortedSignedTensorComparison

/-!
# Exact open values in the expanded spectator palette

The colour numbering reindexes both shores and every exposed state.
At a port the fixed paired colour is the conjunction of its two pins.
Each original placement is evaluated once, with its odd-tag mask.
-/

@[expose] public section

namespace SymPlGH.TwoSorted.Spectator

open SymPlGH
open scoped Classical BigOperators
open SymPlGH.TwoSorted.CyclicBoundaryGadget (weightedBaseValue_uniformEdges)

noncomputable section

variable {l r n period : ℕ} {P : Presentation l r} {R : ResiduePalette P} {word : Fin n → Bool}

/-- Fixed two-coordinate numbering on the two disjoint colour shores. -/
def numberedColour : ((Fin l ⊕ Fin r) × PhysicalSpin) ≃ Fin (l * 8) ⊕ Fin (r * 8) :=
  (Equiv.sumProdDistrib (Fin l) (Fin r) PhysicalSpin).trans
    (Equiv.sumCongr (physicalColourNumber l) (physicalColourNumber r))

/-- Left expanded colours are numbered as physical left colours. -/
@[simp] theorem numberedColour_inl (x : Fin l) (s : PhysicalSpin) :
    numberedColour (r := r) (.inl x,s) = .inl (physicalColourNumber l (x,s)) := rfl

/-- Right expanded colours are numbered as physical right colours. -/
@[simp] theorem numberedColour_inr (y : Fin r) (s : PhysicalSpin) :
    numberedColour (l := l) (.inr y,s) = .inr (physicalColourNumber r (y,s)) := rfl

/-- Numbering keeps the shore. -/
@[simp] theorem numberedColour_shore (x : Fin l ⊕ Fin r) (s : PhysicalSpin) :
    shoreSide (numberedColour (x,s)) = shoreSide x := by
  cases x <;> rfl

/-- The same ordered ports, with each pair of physical colours numbered. -/
def numberedBoundary :
    SymPlGH.TwoSorted.CyclicBoundaryGadget.SpectatorProductBoundary l r n ≃
      (Fin n → Fin (l * 8) ⊕ Fin (r * 8)) :=
  (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Fin l ⊕ Fin r) (fun _ => PhysicalSpin)).symm.trans
    (Equiv.piCongrRight (fun _ => numberedColour))

/-- The numbered boundary numbers each boundary colour. -/
@[simp] theorem numberedBoundary_apply
    (a : SymPlGH.TwoSorted.CyclicBoundaryGadget.SpectatorProductBoundary l r n) (i : Fin n) :
    numberedBoundary a i = numberedColour (a.1 i,a.2 i) := rfl

end
end SymPlGH.TwoSorted.Spectator
