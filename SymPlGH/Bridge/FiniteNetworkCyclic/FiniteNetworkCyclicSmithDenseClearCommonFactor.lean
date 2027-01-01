module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDenseClearColumnCosetStep

/-!
# Common-factor preservation in dense Smith operations

If a divisor divides the fixed modulus, canonical modular row and
column additions retain that divisor on every coefficient formed
from coefficients carrying it. This is the numeric invariant needed
when a minimum-valuation pivot clears an active matrix block.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

/-- Canonical reduction of a modular row addition preserves a common
numeric divisor of the modulus and both input coefficients. -/
theorem dvd_denseAddValue
    (divisor modulus scalar pivot target : ℕ)
    (hmodulus : divisor ∣ modulus)
    (hpivot : divisor ∣ pivot)
    (htarget : divisor ∣ target) :
    divisor ∣ denseAddValue modulus scalar pivot target := by
  unfold denseAddValue
  apply (Nat.dvd_mod_iff hmodulus).2
  exact Nat.dvd_add htarget
    (dvd_mul_of_dvd_right hpivot scalar)

/-- A framed inverse shear also preserves the same common divisor.
This applies to the column writer after replacing its scalar by the
canonical negation. -/
theorem dvd_columnBackwardResidue
    (divisor modulus scalar source current : ℕ)
    (hmodulus : divisor ∣ modulus)
    (hsource : divisor ∣ source)
    (hcurrent : divisor ∣ current) :
    divisor ∣
      (current + modulus - scalar * source % modulus) % modulus := by
  have hproduct : divisor ∣ scalar * source :=
    dvd_mul_of_dvd_right hsource scalar
  have hremainder : divisor ∣ scalar * source % modulus :=
    (Nat.dvd_mod_iff hmodulus).2 hproduct
  have hsum : divisor ∣ current + modulus :=
    Nat.dvd_add hcurrent hmodulus
  exact (Nat.dvd_mod_iff hmodulus).2
    (Nat.dvd_sub hsum hremainder)

/-- The physical selected target coordinate of a dense column
addition inherits divisibility from the old source and target. -/
theorem dvd_denseColumnAddRow_target
    (divisor modulus scalar source target : ℕ)
    (row : List ℕ × ℕ)
    (hmodulus : divisor ∣ modulus)
    (hsourceIndex : source < row.1.length)
    (htargetIndex : target < row.1.length)
    (hsource : divisor ∣ row.1[source])
    (htarget : divisor ∣ row.1[target]) :
    divisor ∣
      (denseColumnAddRow modulus scalar source target row).1[target]?.getD
        0 := by
  have hprinted :
      (denseColumnAddRow modulus scalar source target row).1[target]?.getD
        0 =
        (row.1[target] + modulus -
          negatedScalar modulus scalar * row.1[source] % modulus) %
            modulus := by
    simp [denseColumnAddRow, columnBackwardFramedWord,
      List.getElem?_set_self htargetIndex,
      List.getElem?_eq_getElem hsourceIndex,
      List.getElem?_eq_getElem htargetIndex]
  rw [hprinted]
  exact dvd_columnBackwardResidue divisor modulus
    (negatedScalar modulus scalar) row.1[source] row.1[target]
    hmodulus hsource htarget

/-- Every physical coefficient in the active suffix carries one
common factor. The fixed-width row validity predicate is separate. -/
def DenseActiveDivisible
    (divisor start : ℕ) (system : DenseSystemWord) : Prop :=
  ∀ (row : ℕ) (_ : row < system.2.length)
    (column : ℕ) (_ : column < system.1),
      start ≤ row → start ≤ column →
        divisor ∣
          ((system.2[row]?.getD ([], 0)).1[column]?.getD 0)

/-- One row clearing operation retains the common factor across
the active suffix, including the changed target row. -/
theorem denseClearRowAt_activeDivisible
    (p exponent divisor start target : ℕ)
    (system : DenseSystemWord)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hdivisor : divisor ∣ p ^ exponent)
    (hstart : start < system.2.length)
    (htarget : target < system.2.length)
    (hactive : start ≤ target)
    (hcommon : DenseActiveDivisible divisor start system) :
    DenseActiveDivisible divisor start
      (denseClearRowAt p exponent start target system).2 := by
  intro row hrow column hcolumn hrowActive hcolumnActive
  have hrowInput : row < system.2.length := by
    simpa [denseClearRowAt, denseSelectedAddSystem] using hrow
  have hcolumnInput : column < system.1 := by
    simpa [denseClearRowAt, denseSelectedAddSystem] using hcolumn
  by_cases hchanged : row = target
  · subst row
    have hstartRow := hvalid.2 system.2[start]
      (List.getElem_mem hstart)
    have htargetRow := hvalid.2 system.2[target]
      (List.getElem_mem htarget)
    have hstartColumn : column < system.2[start].1.length := by
      rw [hstartRow.1]
      exact hcolumnInput
    have htargetColumn : column < system.2[target].1.length := by
      rw [htargetRow.1]
      exact hcolumnInput
    have hs : divisor ∣ system.2[start].1[column] := by
      simpa [List.getElem?_eq_getElem hstart,
        List.getElem?_eq_getElem hstartColumn] using
        hcommon start hstart column hcolumnInput
          (le_refl _) hcolumnActive
    have ht : divisor ∣ system.2[target].1[column] := by
      simpa [List.getElem?_eq_getElem htarget,
        List.getElem?_eq_getElem htargetColumn] using
        hcommon target htarget column hcolumnInput
          hactive hcolumnActive
    rw [denseClearRowAt_targetRow p exponent start target system
      hstart htarget]
    rw [denseAddRow_coefficient (p ^ exponent)
      (denseClearRowAt p exponent start target system).1 column
      system.2[start] system.2[target]
      hstartColumn htargetColumn]
    exact dvd_denseAddValue divisor (p ^ exponent)
      (denseClearRowAt p exponent start target system).1
      system.2[start].1[column] system.2[target].1[column]
      hdivisor hs ht
  · rw [denseClearRowAt_otherRow p exponent start target row
      system hrowInput hchanged]
    simpa [List.getElem?_eq_getElem hrowInput] using
      hcommon row hrowInput column hcolumnInput
        hrowActive hcolumnActive

/-- One column clearing operation retains the common factor across
the active suffix, including the changed target column. -/
theorem denseClearColumnAt_activeDivisible
    (p exponent divisor start target : ℕ)
    (system : DenseSystemWord)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hdivisor : divisor ∣ p ^ exponent)
    (hstart : start < system.1)
    (htarget : target < system.1)
    (hactive : start ≤ target)
    (hcommon : DenseActiveDivisible divisor start system) :
    DenseActiveDivisible divisor start
      (denseClearColumnAt p exponent start target system).2 := by
  intro row hrow column hcolumn hrowActive hcolumnActive
  have hrowInput : row < system.2.length := by
    simpa [denseClearColumnAt, denseColumnAddSystem] using hrow
  have hcolumnInput : column < system.1 := by
    simpa [denseClearColumnAt, denseColumnAddSystem] using hcolumn
  have hrowValid := hvalid.2 system.2[row]
    (List.getElem_mem hrowInput)
  have hphysical : column < system.2[row].1.length := by
    rw [hrowValid.1]
    exact hcolumnInput
  rw [denseClearColumnAt_row p exponent start target row
    system hrowInput]
  by_cases hchanged : column = target
  · subst column
    have hstartPhysical : start < system.2[row].1.length := by
      rw [hrowValid.1]
      exact hstart
    have hs : divisor ∣ system.2[row].1[start] := by
      simpa [List.getElem?_eq_getElem hrowInput,
        List.getElem?_eq_getElem hstartPhysical] using
        hcommon row hrowInput start hstart
          hrowActive (le_refl _)
    have ht : divisor ∣ system.2[row].1[target] := by
      simpa [List.getElem?_eq_getElem hrowInput,
        List.getElem?_eq_getElem hphysical] using
        hcommon row hrowInput target htarget
          hrowActive hactive
    exact dvd_denseColumnAddRow_target divisor (p ^ exponent)
      (denseClearColumnAt p exponent start target system).1
      start target system.2[row] hdivisor
      hstartPhysical hphysical hs ht
  · rw [denseColumnAddRow_other (p ^ exponent)
      (denseClearColumnAt p exponent start target system).1
      start target column system.2[row] hphysical hchanged]
    simpa [List.getElem?_eq_getElem hrowInput,
      List.getElem?_eq_getElem hphysical] using
        hcommon row hrowInput column hcolumnInput
          hrowActive hcolumnActive

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
