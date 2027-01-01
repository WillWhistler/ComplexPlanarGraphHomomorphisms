module

public import SymPlGH.Bridge.Palette.PaletteAdjacentWrapContextOpening
public import SymPlGH.Diagram.Glue

/-!
# Exact contraction across the cyclic boundary seam

Deleting the final and initial ports leaves the middle ports in order.
The contracted assignment therefore places one common state at both
ends of the original boundary word. This theorem is independent of any
palette table and applies to ordinary boundary tensors of every width.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram.HalfEdge
open SymPlGH.Encoding.FinRemoval

private theorem wrap_extended
    {d : ℕ} (n : ℕ) (outer : Fin n → Domain d)
    (y : Domain d) :
    extendBoundaryAssignment (wrapPairFirst n) (wrapPairSecond n)
      (outer ∘ removeTwoEquivOfDistinct
        (wrapPairFirst n) (wrapPairSecond n)
        (wrapPair_distinct n)) y =
      Fin.cons y (Fin.snoc outer y) := by
  funext i
  cases i using Fin.cases with
  | zero =>
      simp [extendBoundaryAssignment, wrapPairSecond, firstPairFirst]
  | succ j =>
      cases j using Fin.lastCases with
      | last =>
          have hi : Fin.succ (Fin.last n) = wrapPairFirst n := by
            apply Fin.ext
            simp [wrapPairFirst, lastPairSecond]
          rw [hi, extendBoundaryAssignment_first]
          conv_rhs => rw [←hi]
          simp
      | cast j =>
          have hi : Fin.succ (Fin.castSucc j) ≠ wrapPairFirst n := by
            intro h
            have hv := congrArg Fin.val h
            simp [wrapPairFirst, lastPairSecond] at hv
            omega
          have hz : Fin.succ (Fin.castSucc j) ≠ wrapPairSecond n := by
            intro h
            have hv := congrArg Fin.val h
            simp [wrapPairSecond, firstPairFirst] at hv
          simp only [extendBoundaryAssignment, dite_eq_right hi, dite_eq_right hz, Function.comp_apply]
          have hindex :
              removeTwoEquivOfDistinct (wrapPairFirst n)
                (wrapPairSecond n) (wrapPair_distinct n)
                ⟨Fin.succ (Fin.castSucc j), hi, hz⟩ = j := by
            apply (removeTwoEquivOfDistinct (wrapPairFirst n)
              (wrapPairSecond n) (wrapPair_distinct n)).symm.injective
            rw [Equiv.symm_apply_apply]
            apply Subtype.ext
            apply Fin.ext
            exact (wrapPair_survivor_val n j).symm
          simp [hindex, Fin.cons_succ, Fin.snoc_castSucc]

/-- Closing the final and initial ports evaluates as a sum over the
common state placed at both ends of the original assignment. -/
theorem wrapPair_contract_value
    {d : ℕ} {F : Type} [Field F]
    (n : ℕ) (hostValue : (Fin (n+2) → Domain d) → F)
    (outer : Fin n → Domain d) :
    contractBoundaryPair hostValue
      (wrapPairFirst n) (wrapPairSecond n)
      (outer ∘ removeTwoEquivOfDistinct
        (wrapPairFirst n) (wrapPairSecond n)
        (wrapPair_distinct n)) =
      ∑ y : Domain d, hostValue (Fin.cons y (Fin.snoc outer y)) := by
  classical
  unfold contractBoundaryPair
  apply Finset.sum_congr rfl
  intro y _
  rw [wrap_extended]

end SymPlGH.Bridge
