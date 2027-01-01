module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDensePivotPlacement

/-!
# Physical suffix zeros from the two source-paid dense sweeps

The generated source-paid target lists cover every physical suffix
row and column. The following theorems expose that coverage without
requiring callers to manipulate the encoded target lists.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

/-- The source-paid row sweep retains the literal diagonal pivot
entry because its source row is not a target. -/
theorem denseClearRowSuffixProgram_pivot
    (p exponent start : ℕ) (system : DenseSystemWord)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hstartRow : start < system.2.length)
    (hstartColumn : start < system.1) :
    (((((denseClearRowSuffixProgram p exponent).run
      (start, system)).2.2.2[start]?.getD
        ([], 0)).1[start]?.getD 0)) =
      ((system.2[start]?.getD ([], 0)).1[start]?.getD 0) := by
  have hsame := denseClearRowSuffixProgram_otherRow
    p exponent start start system hvalid hstartRow
      hstartColumn hstartRow (le_refl _)
  rw [hsame]
  simp [List.getElem?_eq_getElem hstartRow]

/-- Every physical suffix row has zero in the pivot column after
the source-paid row sweep. -/
theorem denseClearRowSuffixProgram_zero_physical
    (p exponent start : ℕ) (system : DenseSystemWord)
    (hp : p.Prime) (hexponent : 0 < exponent)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hstartRow : start < system.2.length)
    (hstartColumn : start < system.1)
    (hstartPhysical : start < system.2[start].1.length)
    (hpivotNonzero : system.2[start].1[start] ≠ 0)
    (hcommon : DenseActiveDivisible
      (p ^ truncatedPVal p exponent system.2[start].1[start])
      start system)
    (target : ℕ) (hactive : start < target)
    (hphysical : target < system.2.length) :
    (((((denseClearRowSuffixProgram p exponent).run
      (start, system)).2.2.2[target]?.getD
        ([], 0)).1[start]?.getD 0)) = 0 := by
  exact denseClearRowSuffixProgram_zero p exponent start
    system hp hexponent hvalid hstartRow hstartColumn
    hstartPhysical hpivotNonzero hcommon target
    (denseSuffixRowTargetsProgram_complete start target
      system.2 hactive hphysical)

/-- Every physical suffix column has zero in the pivot row after
the source-paid paired column/coset sweep. -/
theorem denseClearColumnSuffixProgram_zero_physical
    (p exponent start : ℕ)
    (system : DenseSystemWord) (coset : CosetWord)
    (hp : p.Prime) (hexponent : 0 < exponent)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hcoset : CosetValid (p ^ exponent) coset)
    (hwidth : coset.1 = system.1)
    (hstartRow : start < system.2.length)
    (hstartColumn : start < system.1)
    (hstartPhysical : start < system.2[start].1.length)
    (hpivotNonzero : system.2[start].1[start] ≠ 0)
    (hcommon : DenseActiveDivisible
      (p ^ truncatedPVal p exponent system.2[start].1[start])
      start system)
    (target : ℕ) (hactive : start < target)
    (hphysical : target < system.1) :
    (((((denseClearColumnSuffixProgram p exponent).run
      (start, (system, coset))).2.2.1.2[start]?.getD
        ([], 0)).1[target]?.getD 0)) = 0 := by
  exact denseClearColumnSuffixProgram_zero p exponent start
    system coset hp hexponent hvalid hcoset hwidth
    hstartRow hstartColumn hstartPhysical hpivotNonzero
    hcommon target
    (denseSuffixColumnTargetsProgram_complete start target
      system.1 hactive hphysical)

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
