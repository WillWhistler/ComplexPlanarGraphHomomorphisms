module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDensePivotColumnReplayProgram

/-!
# Clearing scalar stability across earlier column updates

The selected pivot column is never a suffix target. Each physical
suffix target appears once. Therefore the scalar computed when the
actual paired sweep reaches a target equals the scalar printed from
the original source pivot row for that target.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity.TM2ThreadedListFold

/-- Prior column updates do not change the scalar chosen for an
untouched physical target column. -/
theorem denseClearColumnFold_scalar_stable
    (p exponent start target : ℕ)
    (system : DenseSystemWord) (coset : CosetWord)
    (consumed : List ℕ)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hcoset : CosetValid (p ^ exponent) coset)
    (hwidth : coset.1 = system.1)
    (hstartRow : start < system.2.length)
    (hstartColumn : start < system.1)
    (htarget : target < system.1)
    (hconsumed : ∀ column ∈ consumed,
      start < column ∧ column < system.1)
    (hnew : target ∉ consumed) :
    let current := (foldWords
      (denseClearColumnFoldStepProgram p exponent).run
        ((start, (system, coset)), consumed)).2.1
    (denseClearColumnAt p exponent start target current).1 =
      (denseClearColumnAt p exponent start target system).1 := by
  have hsource := denseClearColumnFold_otherColumn
    p exponent start start start system coset consumed
      hvalid hcoset hwidth hstartRow hstartColumn
      hstartRow hstartColumn hconsumed
      (fun column hmem => by
        have hbound := (hconsumed column hmem).1
        omega)
  have htargetEq := denseClearColumnFold_otherColumn
    p exponent start start target system coset consumed
      hvalid hcoset hwidth hstartRow hstartColumn
      hstartRow htarget hconsumed
      (fun column hmem => by
        intro heq
        exact hnew (heq ▸ hmem))
  dsimp only
  simp only [denseClearColumnAt]
  rw [hsource, htargetEq]

/-- The earlier row sweep leaves the pivot row literally unchanged,
so it does not alter any later column-clearing scalar. -/
theorem denseClearRowSuffix_columnScalar_stable
    (p exponent start target : ℕ)
    (system : DenseSystemWord)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hstartRow : start < system.2.length)
    (hstartColumn : start < system.1) :
    let rowSystem := ((denseClearRowSuffixProgram p exponent).run
      (start, system)).2.2
    (denseClearColumnAt p exponent start target rowSystem).1 =
      (denseClearColumnAt p exponent start target system).1 := by
  have hsame := denseClearRowSuffixProgram_otherRow
    p exponent start start system hvalid hstartRow
      hstartColumn hstartRow (le_refl _)
  dsimp only
  simp only [denseClearColumnAt]
  rw [hsame]
  simp [List.getElem?_eq_getElem hstartRow]

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
