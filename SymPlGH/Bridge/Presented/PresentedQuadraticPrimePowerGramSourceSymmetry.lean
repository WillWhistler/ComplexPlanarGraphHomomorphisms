module

public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerAutomaticPivot
public import SymPlGH.Core.Finite.FiniteGroupCopyGeneratorGramSymmetry

/-!
# Symmetry interface for a source-printed prime-power Gram word

If every canonical numeric entry prints the polarization of the
corresponding generator and the fixed root is primitive, the
physical Gram rows satisfy the separate symmetry invariant required
by the automatic pair pivot. The theorem accepts the bounded
printer equality only on actual row and column positions; malformed
out-of-range reads are handled by the square-word shape invariant.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Core

/-- Total physical read of a numeric Gram entry. -/
def primePowerGramRead
    (rows : List (List ℕ))
    (row column : ℕ) : ℕ :=
  ((rows[row]?.getD [])[column]?.getD 0)

/-- Every entry read from a prime-power Gram word is below the modulus. -/
theorem primePowerGramRead_lt
    (modulus width : ℕ) (hmodulus : 0 < modulus)
    (rows : List (List ℕ))
    (hrows : PrimePowerSquareGramWord
      modulus width rows)
    (row column : ℕ) :
    primePowerGramRead rows row column < modulus := by
  by_cases hrow : row < rows.length
  · have hdata := hrows.2 rows[row]
      (List.getElem_mem hrow)
    by_cases hcolumn : column < rows[row].length
    · simp only [primePowerGramRead,
        List.getElem?_eq_getElem hrow,
        Option.getD_some,
        List.getElem?_eq_getElem hcolumn]
      exact hdata.2 rows[row][column]
        (List.getElem_mem hcolumn)
    · have hnone := List.getElem?_eq_none
        (Nat.le_of_not_gt hcolumn)
      simp [primePowerGramRead,
        List.getElem?_eq_getElem hrow,
        hnone, hmodulus]
  · have hnone := List.getElem?_eq_none
      (Nat.le_of_not_gt hrow)
    simp [primePowerGramRead, hnone, hmodulus]

private theorem primePowerGramRead_zero_outer
    (modulus width : ℕ)
    (rows : List (List ℕ))
    (hrows : PrimePowerSquareGramWord
      modulus width rows)
    (row column : ℕ) (hrow : width ≤ row) :
    primePowerGramRead rows row column = 0 := by
  have hnone : rows[row]? = none :=
    List.getElem?_eq_none (by
      rw [hrows.1]
      exact hrow)
  simp [primePowerGramRead, hnone]

private theorem primePowerGramRead_zero_column
    (modulus width : ℕ)
    (rows : List (List ℕ))
    (hrows : PrimePowerSquareGramWord
      modulus width rows)
    (row column : ℕ) (hcolumn : width ≤ column) :
    primePowerGramRead rows row column = 0 := by
  by_cases hrow : row < rows.length
  · have hdata := hrows.2 rows[row]
      (List.getElem_mem hrow)
    have hnone : rows[row][column]? = none :=
      List.getElem?_eq_none (by
        rw [hdata.1]
        exact hcolumn)
    simp [primePowerGramRead,
      List.getElem?_eq_getElem hrow, hnone]
  · exact primePowerGramRead_zero_outer
      modulus width rows hrows row column
      (by rw [← hrows.1]; omega)

/-- A canonical source-printed Gram whose root powers are the
generator polarizations is symmetric as a physical numeric word. -/
theorem primePowerGramSource_symmetric
    {X : Type*} [AddCommGroup X]
    (L : AddSubgroup X) (phase : L → ℂ)
    (modulus width : ℕ)
    (hmodulus : 0 < modulus)
    (root : ℂ) (hroot : IsPrimitiveRoot root modulus)
    (rows : List (List ℕ))
    (hrows : PrimePowerSquareGramWord
      modulus width rows)
    (generator : Fin width → L)
    (hpolar : ∀ i j : Fin width,
      root ^ primePowerGramRead rows i.val j.val =
        groupCopyPolarization L phase
          (generator i) (generator j)) :
    PrimePowerSymmetricGramWord rows := by
  change ∀ row column,
    primePowerGramRead rows row column =
      primePowerGramRead rows column row
  intro row column
  by_cases hrow : row < width
  · by_cases hcolumn : column < width
    · exact groupCopyGeneratorGram_residue_symm
        L phase generator modulus root hroot
        (fun i j : Fin width =>
          primePowerGramRead rows i.val j.val)
        (by intro i j
            exact primePowerGramRead_lt
              modulus width hmodulus rows hrows
              i.val j.val)
        hpolar ⟨row, hrow⟩ ⟨column, hcolumn⟩
    · rw [primePowerGramRead_zero_column
        modulus width rows hrows row column
          (Nat.le_of_not_gt hcolumn),
        primePowerGramRead_zero_outer
          modulus width rows hrows column row
          (Nat.le_of_not_gt hcolumn)]
  · rw [primePowerGramRead_zero_outer
      modulus width rows hrows row column
        (Nat.le_of_not_gt hrow),
      primePowerGramRead_zero_column
        modulus width rows hrows column row
        (Nat.le_of_not_gt hrow)]

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
