module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDenseSolution
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicDiagonalLookupProgram

/-!
# Rectangular dense diagonal systems

A Smith output may have fewer rows than variables or more rows than
variables. This profile says every physical row has support only on
the column with its row index; hence rows beyond the variable count
are zero equations. The lemmas compute both cases without assuming a
square matrix.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

/-- Off-diagonal coefficients of every physical row vanish. For a
row index beyond the declared width, every coefficient vanishes. -/
def DenseDiagonalProfile (system : DenseSystemWord) : Prop :=
  ∀ (rowIndex : ℕ) (hrow : rowIndex < system.2.length),
    ∀ column : Fin system.1,
      column.val ≠ rowIndex →
        ((system.2[rowIndex]'hrow).1[column.val]?.getD 0) = 0

/-- A row supported on its numbered diagonal column evaluates to its
one surviving scalar product. -/
theorem denseCyclicRowValue_diagonal
    (modulus count rowIndex : ℕ)
    (coefficients labels : List ℕ)
    (hrowIndex : rowIndex < count)
    (hzero : ∀ column : Fin count,
      column.val ≠ rowIndex →
        coefficients[column.val]?.getD 0 = 0) :
    denseCyclicRowValue modulus count coefficients labels =
      ((coefficients[rowIndex]?.getD 0 : ℕ) : ZMod modulus) *
        ((labels[rowIndex]?.getD 0 : ℕ) : ZMod modulus) := by
  let chosen : Fin count := ⟨rowIndex, hrowIndex⟩
  unfold denseCyclicRowValue
  apply Finset.sum_eq_single_of_mem chosen (by simp)
  intro column _ hne
  have hcolumn : column.val ≠ rowIndex := by
    intro heq
    exact hne (Fin.ext heq)
  simp [hzero column hcolumn]

/-- A row numbered beyond the width has value zero under the
diagonal profile. -/
theorem denseCyclicRowValue_zero_tail
    (modulus count rowIndex : ℕ)
    (coefficients labels : List ℕ)
    (hrowIndex : count ≤ rowIndex)
    (hzero : ∀ column : Fin count,
      column.val ≠ rowIndex →
        coefficients[column.val]?.getD 0 = 0) :
    denseCyclicRowValue modulus count coefficients labels = 0 := by
  unfold denseCyclicRowValue
  apply Finset.sum_eq_zero
  intro column _
  have hcolumn : column.val ≠ rowIndex := by
    omega
  simp [hzero column hcolumn]

/-- The diagonal scalar or zero-tail row formula for every physical
row, with no rectangularity assumption. -/
theorem DenseDiagonalProfile.rowValue
    (system : DenseSystemWord)
    (hprofile : DenseDiagonalProfile system)
    (modulus rowIndex : ℕ)
    (hrow : rowIndex < system.2.length)
    (labels : List ℕ) :
    denseCyclicRowValue modulus system.1
        system.2[rowIndex].1 labels =
      if rowIndex < system.1 then
        ((system.2[rowIndex].1[rowIndex]?.getD 0 : ℕ) :
          ZMod modulus) *
          ((labels[rowIndex]?.getD 0 : ℕ) : ZMod modulus)
      else 0 := by
  by_cases h : rowIndex < system.1
  · simp only [ite_eq_left h]
    exact denseCyclicRowValue_diagonal modulus system.1 rowIndex
      system.2[rowIndex].1 labels h
        (hprofile rowIndex hrow)
  · simp only [ite_eq_right h]
    exact denseCyclicRowValue_zero_tail modulus system.1 rowIndex
      system.2[rowIndex].1 labels (Nat.le_of_not_gt h)
        (hprofile rowIndex hrow)

/-- Each physical diagonal row is one canonical congruence; a row
beyond the variable width is consistent exactly when its target is
zero. -/
theorem DenseDiagonalProfile.rowEquation_iff
    (modulus : ℕ) (system : DenseSystemWord)
    (hvalid : DenseSystemValid modulus system)
    (hprofile : DenseDiagonalProfile system)
    (rowIndex : ℕ) (hrow : rowIndex < system.2.length)
    (labels : List ℕ) :
    denseCyclicRowValue modulus system.1
        system.2[rowIndex].1 labels =
          (system.2[rowIndex].2 : ZMod modulus) ↔
      if rowIndex < system.1 then
        (system.2[rowIndex].1[rowIndex]?.getD 0) *
          (labels[rowIndex]?.getD 0) % modulus =
            system.2[rowIndex].2
      else system.2[rowIndex].2 = 0 := by
  have htarget : system.2[rowIndex].2 < modulus :=
    (hvalid.2 system.2[rowIndex]
      (List.getElem_mem hrow)).2.1
  rw [hprofile.rowValue system modulus rowIndex hrow labels]
  by_cases hindex : rowIndex < system.1
  · simp only [ite_eq_left hindex]
    have htargetMod : system.2[rowIndex].2 % modulus =
        system.2[rowIndex].2 := Nat.mod_eq_of_lt htarget
    simpa only [Nat.cast_mul, htargetMod] using
      ZMod.natCast_eq_natCast_iff'
        ((system.2[rowIndex].1[rowIndex]?.getD 0) *
          (labels[rowIndex]?.getD 0))
        system.2[rowIndex].2 modulus
  · simp only [ite_eq_right hindex]
    constructor
    · intro hzero
      have hcast :=
        (ZMod.natCast_eq_natCast_iff' 0
          system.2[rowIndex].2 modulus).1 (by simpa using hzero)
      simpa [Nat.mod_eq_of_lt htarget] using hcast.symm
    · intro hzero
      simp [hzero]

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
