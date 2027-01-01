module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicDenseDiagonalExtract

/-!
# Exact rectangular diagonal-system semantics

For a canonical dense system whose off-diagonal coefficients vanish,
the complete solution predicate is a scalar equation per variable
together with zero targets on physical rows beyond the width. Missing
rows become the valid equation `0·x=0`.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

/-- The physical dense system and its extracted scalar list have
exactly the same canonical solutions when the zero tail is consistent.
The zero-tail condition is exposed rather than hidden in the scalar
lookup program. -/
theorem denseDiagonal_solution_iff
    (modulus : ℕ) (system : DenseSystemWord)
    (hvalid : DenseSystemValid modulus system)
    (hprofile : DenseDiagonalProfile system)
    (labels : List ℕ) :
    DenseSystemSolution modulus system labels ↔
      DenseDiagonalZeroTail system ∧
        DiagonalListSolution modulus
          (denseDiagonalEquations modulus hvalid.1 system) labels := by
  constructor
  · rintro ⟨_, hlength, hcanonical, hrows⟩
    have htail : DenseDiagonalZeroTail system := by
      intro rowIndex hrow hlarge
      have hvalue := hrows system.2[rowIndex]
        (List.getElem_mem hrow)
      have hiff := hprofile.rowEquation_iff modulus system hvalid
        rowIndex hrow labels
      have hraw := hiff.mp hvalue
      simpa [Nat.not_lt.mpr hlarge] using hraw
    refine ⟨htail, ?_⟩
    refine ⟨by simpa using hlength, hcanonical, ?_⟩
    have hdim := denseDiagonalEquations_length modulus hvalid.1 system
    intro coordinate
    let actual : Fin system.1 := Fin.cast hdim coordinate
    have hactual : actual.val = coordinate.val := rfl
    have hsmall : coordinate.val < system.1 := by
      simpa only [hactual] using actual.isLt
    by_cases hrow : coordinate.val < system.2.length
    · have hpair := denseDiagonalEquationAt_present modulus
        hvalid.1 system hvalid actual (by simpa [hactual] using hrow)
      have hvalue := hrows system.2[coordinate.val]
        (List.getElem_mem hrow)
      have hiff := hprofile.rowEquation_iff modulus system hvalid
        coordinate.val hrow labels
      have hscalar := hiff.mp hvalue
      rw [denseDiagonalEquations_get]
      simpa [actual, hpair.1, hpair.2, hsmall] using hscalar
    · have hmissing := denseDiagonalEquationAt_missing modulus
        hvalid.1 system actual (by simpa [hactual] using
          (Nat.le_of_not_gt hrow))
      rw [denseDiagonalEquations_get]
      change (denseDiagonalEquationAt modulus hvalid.1 system
        actual).1.val * (labels[coordinate.val]?.getD 0) % modulus =
          (denseDiagonalEquationAt modulus hvalid.1 system actual).2.val
      rw [hmissing]
      simp
  · rintro ⟨htail, hlength, hcanonical, hscalar⟩
    have hdim := denseDiagonalEquations_length modulus hvalid.1 system
    refine ⟨hvalid, by simpa using hlength, hcanonical, ?_⟩
    intro row hrow
    obtain ⟨rowIndex, hindex, rfl⟩ :=
      List.mem_iff_getElem.mp hrow
    have hiff := hprofile.rowEquation_iff modulus system hvalid
      rowIndex hindex labels
    apply hiff.mpr
    by_cases hsmall : rowIndex < system.1
    · let coordinate : Fin system.1 := ⟨rowIndex, hsmall⟩
      have hpair := denseDiagonalEquationAt_present modulus
        hvalid.1 system hvalid coordinate hindex
      let printed : Fin
          (denseDiagonalEquations modulus hvalid.1 system).length :=
        Fin.cast hdim.symm coordinate
      have hprinted : Fin.cast hdim printed = coordinate := by
        apply Fin.ext
        rfl
      have hequation := hscalar printed
      rw [denseDiagonalEquations_get] at hequation
      rw [hprinted] at hequation
      simpa [hsmall, coordinate, printed, hpair.1, hpair.2]
        using hequation
    · simpa [hsmall] using
        htail rowIndex hindex (Nat.le_of_not_gt hsmall)

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
