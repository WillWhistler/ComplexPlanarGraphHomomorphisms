module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDensePivotStepCorrect
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDenseClearRowSweepZero
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDenseClearColumnSweepZero

/-!
# Untouched physical coordinates in source-paid dense sweeps

The row sweep changes only rows after its pivot. The paired column
and coset sweep changes only columns after its pivot. These literal
equalities retain earlier diagonal entries during Smith iteration.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

/-- Every row at or before the pivot is literally unchanged by the
source-paid suffix row sweep. -/
theorem denseClearRowSuffixProgram_otherRow
    (p exponent start read : ℕ) (system : DenseSystemWord)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hstartRow : start < system.2.length)
    (hstartColumn : start < system.1)
    (hread : read < system.2.length)
    (hbefore : read ≤ start) :
    (((denseClearRowSuffixProgram p exponent).run
      (start, system)).2.2.2[read]?.getD ([], 0)) =
        system.2[read] := by
  rw [denseClearRowSuffixProgram_run p exponent start system
    hvalid hstartRow hstartColumn]
  exact denseClearRowFold_otherRow p exponent start read system
    (denseSuffixRowTargetsProgram.run (start, system.2))
      hvalid hstartRow hstartColumn hread
      (fun target hmem =>
        (denseSuffixRowTargetsProgram_bounds start system.2
          target hmem).2)
      (fun target hmem => by
        have htarget := (denseSuffixRowTargetsProgram_bounds
          start system.2 target hmem).1
        omega)

/-- Every column at or before the pivot has the same literal
coefficient in each physical row after the source-paid paired
column/coset sweep. -/
theorem denseClearColumnSuffixProgram_otherColumn
    (p exponent start row read : ℕ)
    (system : DenseSystemWord) (coset : CosetWord)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hcoset : CosetValid (p ^ exponent) coset)
    (hwidth : coset.1 = system.1)
    (hstartRow : start < system.2.length)
    (hstartColumn : start < system.1)
    (hrow : row < system.2.length)
    (hread : read < system.1)
    (hbefore : read ≤ start) :
    (((((denseClearColumnSuffixProgram p exponent).run
      (start, (system, coset))).2.2.1.2[row]?.getD
        ([], 0)).1[read]?.getD 0)) =
      ((system.2[row]?.getD ([], 0)).1[read]?.getD 0) := by
  rw [denseClearColumnSuffixProgram_run p exponent start system
    coset hvalid hcoset hwidth hstartRow hstartColumn]
  exact denseClearColumnFold_otherColumn p exponent start row read
    system coset
    (denseSuffixColumnTargetsProgram.run (start, system.1))
      hvalid hcoset hwidth hstartRow hstartColumn hrow hread
      (fun target hmem =>
        denseSuffixColumnTargetsProgram_bounds start system.1
          target hmem)
      (fun target hmem => by
        have htarget := (denseSuffixColumnTargetsProgram_bounds
          start system.1 target hmem).1
        omega)

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
