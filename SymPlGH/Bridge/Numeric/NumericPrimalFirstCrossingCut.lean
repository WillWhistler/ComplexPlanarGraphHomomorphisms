module

public import SymPlGH.Bridge.Numeric.NumericPrimalFirstCrossingProgram

/-!
# Exhaustion of the physical first-crossing scan

If a supplied directed endpoint row contains a crossing from the
reached IDs to a fresh ID, the source-paid first-crossing scan returns
an actual numbered dart.
-/

@[expose] public section

namespace SymPlGH.Bridge

/-- A present physical crossing prevents an exhausted scan. -/
theorem numericPrimalFirstCrossingProgram_ne_none
    (endpoints : List (ℕ × ℕ)) (reached : List ℕ)
    (edge : ℕ × ℕ)
    (hentry : edge ∈ endpoints)
    (hbefore : edge.1 ∈ reached)
    (hafter : edge.2 ∉ reached) :
    numericPrimalFirstCrossingProgram.run
      (endpoints, reached) ≠ none := by
  obtain ⟨index, hindex, hvalue⟩ :=
    List.mem_iff_getElem.mp hentry
  have hindexed :
      (index, endpoints[index]) ∈
        endpoints.mapIdx (fun position value =>
          (position, value)) := by
    rw [List.mapIdx_eq_ofFn, List.mem_ofFn]
    exact ⟨⟨index, hindex⟩, rfl⟩
  have hcross :
      numericPrimalCrosses reached endpoints[index] = true := by
    rw [hvalue]
    simp [numericPrimalCrosses, hbefore, hafter]
  have hfiltered :
      (index, endpoints[index]) ∈
        (endpoints.mapIdx (fun position value =>
          (position, value))).filter
            (fun item => numericPrimalCrosses reached item.2) :=
    List.mem_filter.mpr ⟨hindexed, hcross⟩
  intro hnone
  rw [numericPrimalFirstCrossingProgram_run] at hnone
  have hempty :
      (endpoints.mapIdx (fun position value =>
        (position, value))).filter
          (fun item => numericPrimalCrosses reached item.2) = [] := by
    apply List.length_eq_zero_iff.mp
    have hlength := List.getElem?_eq_none_iff.mp hnone
    omega
  rw [hempty] at hfiltered
  simp at hfiltered

end SymPlGH.Bridge
