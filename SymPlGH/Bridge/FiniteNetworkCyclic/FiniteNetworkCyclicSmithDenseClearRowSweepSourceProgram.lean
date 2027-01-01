module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDenseClearRowSweepCap

/-!
# Source-generated cap for a dense pivot-column row sweep

The standard TM2 computes a cubic unary cap from the literal
original state bits, prints the physical suffix-row target list, and
runs the capped clearing fold. Canonical valid inputs satisfy the cap
bound proved for every ordinary prefix, so their printed output is
the exact ordinary row sweep.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev N_finiteNetworkCyclicSmithDenseClearRowSweepSourceProgram := natBitEncoding
abbrev NL_finiteNetworkCyclicSmithDenseClearRowSweepSourceProgram := listBitEncoding N_finiteNetworkCyclicSmithDenseClearRowSweepSourceProgram
abbrev Row_finiteNetworkCyclicSmithDenseClearRowSweepSourceProgram := prodBitEncoding NL_finiteNetworkCyclicSmithDenseClearRowSweepSourceProgram N_finiteNetworkCyclicSmithDenseClearRowSweepSourceProgram
abbrev Rows_finiteNetworkCyclicSmithDenseClearRowSweepSourceProgram := listBitEncoding Row_finiteNetworkCyclicSmithDenseClearRowSweepSourceProgram
noncomputable abbrev FiniteNetworkCyclicSmithDenseClearRowSweepSourceProgram.DenseEncoding :=
  prodBitEncoding unaryNatBitEncoding Rows_finiteNetworkCyclicSmithDenseClearRowSweepSourceProgram
open FiniteNetworkCyclicSmithDenseClearRowSweepSourceProgram
noncomputable abbrev State_finiteNetworkCyclicSmithDenseClearRowSweepSourceProgram :=
  prodBitEncoding N_finiteNetworkCyclicSmithDenseClearRowSweepSourceProgram DenseEncoding

/-- Polynomial unary cap printed from the complete source state. -/
noncomputable def denseClearRowSourceCapProgram
    (p exponent : ℕ) :
    Program (ℕ × DenseSystemWord) ℕ State_finiteNetworkCyclicSmithDenseClearRowSweepSourceProgram unaryNatBitEncoding :=
  physicalMonomialBudget State_finiteNetworkCyclicSmithDenseClearRowSweepSourceProgram
    (64 * (N_finiteNetworkCyclicSmithDenseClearRowSweepSourceProgram.size (p ^ exponent) + 2)) 3

/-- The source cap program computes the cap of the row sweep. -/
@[simp] theorem denseClearRowSourceCapProgram_run
    (p exponent start : ℕ) (system : DenseSystemWord) :
    (denseClearRowSourceCapProgram p exponent).run
      (start, system) =
        64 * (N_finiteNetworkCyclicSmithDenseClearRowSweepSourceProgram.size (p ^ exponent) + 2) *
          (State_finiteNetworkCyclicSmithDenseClearRowSweepSourceProgram.size (start, system) + 1) ^ 3 := by
  simp [denseClearRowSourceCapProgram]

/-- Full source-paid row-sweep compiler. The output retains the
printed unary cap and pivot index alongside the changed matrix. -/
noncomputable def denseClearRowSuffixProgram
    (p exponent : ℕ) :
    Program (ℕ × DenseSystemWord)
      (ℕ × (ℕ × DenseSystemWord)) State_finiteNetworkCyclicSmithDenseClearRowSweepSourceProgram
      (cappedThreadStateEncoding State_finiteNetworkCyclicSmithDenseClearRowSweepSourceProgram) := by
  let initial : Program _ (ℕ × DenseSystemWord) State_finiteNetworkCyclicSmithDenseClearRowSweepSourceProgram State_finiteNetworkCyclicSmithDenseClearRowSweepSourceProgram :=
    Program.identity State_finiteNetworkCyclicSmithDenseClearRowSweepSourceProgram
  let start : Program _ ℕ State_finiteNetworkCyclicSmithDenseClearRowSweepSourceProgram N_finiteNetworkCyclicSmithDenseClearRowSweepSourceProgram :=
    projectFirst N_finiteNetworkCyclicSmithDenseClearRowSweepSourceProgram DenseEncoding
  let system : Program _ DenseSystemWord State_finiteNetworkCyclicSmithDenseClearRowSweepSourceProgram DenseEncoding :=
    projectSecond N_finiteNetworkCyclicSmithDenseClearRowSweepSourceProgram DenseEncoding
  let rows : Program _ (List (List ℕ × ℕ)) State_finiteNetworkCyclicSmithDenseClearRowSweepSourceProgram Rows_finiteNetworkCyclicSmithDenseClearRowSweepSourceProgram :=
    (projectSecond unaryNatBitEncoding Rows_finiteNetworkCyclicSmithDenseClearRowSweepSourceProgram).comp system
  let targets : Program _ (List ℕ) State_finiteNetworkCyclicSmithDenseClearRowSweepSourceProgram (listBitEncoding N_finiteNetworkCyclicSmithDenseClearRowSweepSourceProgram) :=
    denseSuffixRowTargetsProgram.comp (start.fanout rows)
  let cap : Program _ ℕ State_finiteNetworkCyclicSmithDenseClearRowSweepSourceProgram unaryNatBitEncoding :=
    denseClearRowSourceCapProgram p exponent
  exact (denseClearRowCappedFoldProgram p exponent).comp
    ((cap.fanout initial).fanout targets)

/-- A valid canonical source gets the exact complete row sweep,
with no supplied size cap or target list. -/
theorem denseClearRowSuffixProgram_run
    (p exponent start : ℕ) (system : DenseSystemWord)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hstartRow : start < system.2.length)
    (hstartColumn : start < system.1) :
    (denseClearRowSuffixProgram p exponent).run
        (start, system) =
      (64 * (N_finiteNetworkCyclicSmithDenseClearRowSweepSourceProgram.size (p ^ exponent) + 2) *
          (State_finiteNetworkCyclicSmithDenseClearRowSweepSourceProgram.size (start, system) + 1) ^ 3,
        foldWords (denseClearRowFoldStepProgram p exponent).run
          ((start, system),
            denseSuffixRowTargetsProgram.run (start, system.2))) := by
  change (denseClearRowCappedFoldProgram p exponent).run
    (((denseClearRowSourceCapProgram p exponent).run
        (start, system), (start, system)),
      denseSuffixRowTargetsProgram.run (start, system.2)) = _
  rw [denseClearRowSourceCapProgram_run]
  apply denseClearRowCappedFoldProgram_exact
  intro consumed remaining hsplit
  apply denseClearRowFold_prefix_sourceCap p exponent start
    system (denseSuffixRowTargetsProgram.run (start, system.2))
    hvalid hstartRow hstartColumn
  · intro target hmem
    exact (denseSuffixRowTargetsProgram_bounds start system.2
      target hmem).2
  · simpa only [denseSuffixRowTargetsProgram_run] using hsplit

/-- The fully source-paid row sweep clears the pivot column in every
physical suffix row on canonical prime-power input. -/
theorem denseClearRowSuffixProgram_zero
    (p exponent start : ℕ) (system : DenseSystemWord)
    (hp : p.Prime) (hexponent : 0 < exponent)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hstartRow : start < system.2.length)
    (hstartColumn : start < system.1)
    (hstartPhysical : start < system.2[start].1.length)
    (hpivotNonzero : system.2[start].1[start] ≠ 0)
    (hcommon : DenseActiveDivisible
      (p ^ truncatedPVal p exponent system.2[start].1[start])
      start system) :
    ∀ target ∈ denseSuffixRowTargetsProgram.run (start, system.2),
      (((((denseClearRowSuffixProgram p exponent).run
        (start, system)).2.2.2[target]?.getD
          ([], 0)).1[start]?.getD 0)) = 0 := by
  rw [denseClearRowSuffixProgram_run p exponent start system
    hvalid hstartRow hstartColumn]
  exact denseClearRowFold_zero_targets p exponent start system
    (denseSuffixRowTargetsProgram.run (start, system.2))
      hp hexponent hvalid hstartRow hstartColumn hstartPhysical
      hpivotNonzero hcommon
      (fun target hmem =>
        denseSuffixRowTargetsProgram_bounds start system.2
          target hmem)
      (denseSuffixRowTargetsProgram_nodup start system.2)

/-- The same printed source-paid result preserves canonical rows,
processed-block separation, active divisibility, and the exact
numeric solution set. -/
theorem denseClearRowSuffixProgram_invariants
    (p exponent divisor start : ℕ)
    (system : DenseSystemWord)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hdivisor : divisor ∣ p ^ exponent)
    (hstartRow : start < system.2.length)
    (hstartColumn : start < system.1)
    (hseparated : DenseProcessedBlockSeparated start system)
    (hcommon : DenseActiveDivisible divisor start system) :
    ∃ output : DenseSystemWord,
      (denseClearRowSuffixProgram p exponent).run
        (start, system) =
          (64 * (N_finiteNetworkCyclicSmithDenseClearRowSweepSourceProgram.size (p ^ exponent) + 2) *
            (State_finiteNetworkCyclicSmithDenseClearRowSweepSourceProgram.size (start, system) + 1) ^ 3,
            (start, output)) ∧
      DenseSystemValid (p ^ exponent) output ∧
      (output.1 = system.1 ∧
        output.2.length = system.2.length) ∧
      DenseProcessedBlockSeparated start output ∧
      DenseActiveDivisible divisor start output ∧
      (∀ labels : List ℕ,
        DenseSystemSolution (p ^ exponent) output labels ↔
          DenseSystemSolution (p ^ exponent) system labels) := by
  obtain ⟨output, hfold, houtValid, houtShape,
      houtSeparated, houtCommon, houtSolution⟩ :=
    denseClearRowFold_invariants p exponent divisor start system
      (denseSuffixRowTargetsProgram.run (start, system.2))
      hvalid hdivisor hstartRow hstartColumn
      (fun target hmem =>
        denseSuffixRowTargetsProgram_bounds start system.2
          target hmem)
      hseparated hcommon
  refine ⟨output, ?_, houtValid, houtShape,
    houtSeparated, houtCommon, houtSolution⟩
  rw [denseClearRowSuffixProgram_run p exponent start system
    hvalid hstartRow hstartColumn, hfold]

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
