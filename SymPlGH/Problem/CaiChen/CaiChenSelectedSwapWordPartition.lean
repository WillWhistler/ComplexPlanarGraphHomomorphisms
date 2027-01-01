module

public import SymPlGH.Problem.CaiChen.CaiChenSelectedSwapWordProgram
public import SymPlGH.Problem.Nonplanar.NonplanarFiniteTypeClassPrefix

/-!
# Type Partition for the costed selected-coordinate word

The word printed from the physical transposition table transports
tuples exactly as a single first/selected coordinate exchange.
Thus the finite-type swapped-row Type Partition theorem applies to
the actual word consumed by the frame machine.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Problem

/-- Applying the selected swap word to a relation is the typed swap moving the chosen coordinate. -/
theorem selectedSwapWordPositionsPositive_relation_eq_swap
    {d n : ℕ} (hpositive : 0 < n)
    (chosen : Fin n)
    (relation : (Fin n → Fin d) → Prop) :
    AdjacentSwapRelationSequence relation
      (selectedSwapWordPositionsPositive hpositive chosen) =
    SwappedRelation relation ⟨0, hpositive⟩ chosen := by
  funext tuple
  apply propext
  rw [adjacentSwapRelationSequence_iff_inverse,
    selectedSwapWordPositionsPositive_inverse_eq_swap]
  rfl

/-- Applying the selected swap word to a labelling is the labelling composed with the inverse typed
    swap. -/
theorem selectedSwapWordPositionsPositive_label_eq_swap
    {d n : ℕ} (hpositive : 0 < n)
    (chosen : Fin n)
    (label : (Fin n → Fin d) → Fin d) :
    (fun tuple => label
      (inverseTypedSwapSequence
        (selectedSwapWordPositionsPositive hpositive chosen) tuple)) =
    (fun tuple => label
      (swapTuple ⟨0, hpositive⟩ chosen tuple)) := by
  funext tuple
  rw [selectedSwapWordPositionsPositive_inverse_eq_swap]

end SymPlGH.Problem.CaiChen
