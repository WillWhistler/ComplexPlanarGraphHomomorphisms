module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDenseClearColumnSweepCap

/-!
# Source-paid dense pivot-row column sweep

The complete matrix/coset source word determines a polynomial unary
cap. The declared unary matrix width prints the physical suffix-column
indices. Canonical same-width inputs run the exact ordinary fold with
no externally supplied cap or target list.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev N_finiteNetworkCyclicSmithDenseClearColumnSweepSourceProgram := natBitEncoding
abbrev NL_finiteNetworkCyclicSmithDenseClearColumnSweepSourceProgram := listBitEncoding N_finiteNetworkCyclicSmithDenseClearColumnSweepSourceProgram
abbrev Row_finiteNetworkCyclicSmithDenseClearColumnSweepSourceProgram := prodBitEncoding NL_finiteNetworkCyclicSmithDenseClearColumnSweepSourceProgram N_finiteNetworkCyclicSmithDenseClearColumnSweepSourceProgram
abbrev Rows_finiteNetworkCyclicSmithDenseClearColumnSweepSourceProgram := listBitEncoding Row_finiteNetworkCyclicSmithDenseClearColumnSweepSourceProgram
noncomputable abbrev FiniteNetworkCyclicSmithDenseClearColumnSweepSourceProgram.DenseEncoding :=
  prodBitEncoding unaryNatBitEncoding Rows_finiteNetworkCyclicSmithDenseClearColumnSweepSourceProgram
open FiniteNetworkCyclicSmithDenseClearColumnSweepSourceProgram
noncomputable abbrev FiniteNetworkCyclicSmithDenseClearColumnSweepSourceProgram.PairEncoding :=
  prodBitEncoding DenseEncoding cosetEncoding
noncomputable abbrev State_finiteNetworkCyclicSmithDenseClearColumnSweepSourceProgram :=
  prodBitEncoding N_finiteNetworkCyclicSmithDenseClearColumnSweepSourceProgram PairEncoding

/-- Polynomial unary cap printed from the complete matrix/coset
source word. -/
noncomputable def denseClearColumnSourceCapProgram
    (p exponent : ℕ) :
    Program (ℕ × (DenseSystemWord × CosetWord)) ℕ
      State_finiteNetworkCyclicSmithDenseClearColumnSweepSourceProgram unaryNatBitEncoding :=
  physicalMonomialBudget State_finiteNetworkCyclicSmithDenseClearColumnSweepSourceProgram
    (256 * (N_finiteNetworkCyclicSmithDenseClearColumnSweepSourceProgram.size (p ^ exponent) + 2)) 3

/-- The source cap program computes the cap of the column sweep. -/
@[simp] theorem denseClearColumnSourceCapProgram_run
    (p exponent start : ℕ)
    (system : DenseSystemWord) (coset : CosetWord) :
    (denseClearColumnSourceCapProgram p exponent).run
      (start, (system, coset)) =
        256 * (N_finiteNetworkCyclicSmithDenseClearColumnSweepSourceProgram.size (p ^ exponent) + 2) *
          (State_finiteNetworkCyclicSmithDenseClearColumnSweepSourceProgram.size (start, (system, coset)) + 1) ^ 3 := by
  simp [denseClearColumnSourceCapProgram]

/-- The full standard-TM2 compiler carries the cap and pivot index
alongside the changed matrix and coset word. -/
noncomputable def denseClearColumnSuffixProgram
    (p exponent : ℕ) :
    Program (ℕ × (DenseSystemWord × CosetWord))
      (ℕ × (ℕ × (DenseSystemWord × CosetWord))) State_finiteNetworkCyclicSmithDenseClearColumnSweepSourceProgram
      (cappedThreadStateEncoding State_finiteNetworkCyclicSmithDenseClearColumnSweepSourceProgram) := by
  let initial : Program _ (ℕ × (DenseSystemWord × CosetWord))
      State_finiteNetworkCyclicSmithDenseClearColumnSweepSourceProgram State_finiteNetworkCyclicSmithDenseClearColumnSweepSourceProgram := Program.identity State_finiteNetworkCyclicSmithDenseClearColumnSweepSourceProgram
  let start : Program _ ℕ State_finiteNetworkCyclicSmithDenseClearColumnSweepSourceProgram N_finiteNetworkCyclicSmithDenseClearColumnSweepSourceProgram :=
    projectFirst N_finiteNetworkCyclicSmithDenseClearColumnSweepSourceProgram PairEncoding
  let pair : Program _ (DenseSystemWord × CosetWord)
      State_finiteNetworkCyclicSmithDenseClearColumnSweepSourceProgram PairEncoding := projectSecond N_finiteNetworkCyclicSmithDenseClearColumnSweepSourceProgram PairEncoding
  let system : Program _ DenseSystemWord State_finiteNetworkCyclicSmithDenseClearColumnSweepSourceProgram DenseEncoding :=
    (projectFirst DenseEncoding cosetEncoding).comp pair
  let width : Program _ ℕ State_finiteNetworkCyclicSmithDenseClearColumnSweepSourceProgram unaryNatBitEncoding :=
    (projectFirst unaryNatBitEncoding Rows_finiteNetworkCyclicSmithDenseClearColumnSweepSourceProgram).comp system
  let targets : Program _ (List ℕ) State_finiteNetworkCyclicSmithDenseClearColumnSweepSourceProgram (listBitEncoding N_finiteNetworkCyclicSmithDenseClearColumnSweepSourceProgram) :=
    denseSuffixColumnTargetsProgram.comp (start.fanout width)
  let cap : Program _ ℕ State_finiteNetworkCyclicSmithDenseClearColumnSweepSourceProgram unaryNatBitEncoding :=
    denseClearColumnSourceCapProgram p exponent
  exact (denseClearColumnCappedFoldProgram p exponent).comp
    ((cap.fanout initial).fanout targets)

/-- A valid canonical source and same-width coset receive the exact
complete column/coset sweep. -/
theorem denseClearColumnSuffixProgram_run
    (p exponent start : ℕ)
    (system : DenseSystemWord) (coset : CosetWord)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hcoset : CosetValid (p ^ exponent) coset)
    (hwidth : coset.1 = system.1)
    (hrow : start < system.2.length)
    (hstart : start < system.1) :
    (denseClearColumnSuffixProgram p exponent).run
        (start, (system, coset)) =
      (256 * (N_finiteNetworkCyclicSmithDenseClearColumnSweepSourceProgram.size (p ^ exponent) + 2) *
          (State_finiteNetworkCyclicSmithDenseClearColumnSweepSourceProgram.size (start, (system, coset)) + 1) ^ 3,
        foldWords (denseClearColumnFoldStepProgram p exponent).run
          ((start, (system, coset)),
            denseSuffixColumnTargetsProgram.run
              (start, system.1))) := by
  change (denseClearColumnCappedFoldProgram p exponent).run
    (((denseClearColumnSourceCapProgram p exponent).run
        (start, (system, coset)), (start, (system, coset))),
      denseSuffixColumnTargetsProgram.run (start, system.1)) = _
  rw [denseClearColumnSourceCapProgram_run]
  apply denseClearColumnCappedFoldProgram_exact
  intro consumed remaining hsplit
  apply denseClearColumnFold_prefix_sourceCap p exponent start
    system coset (denseSuffixColumnTargetsProgram.run
      (start, system.1)) consumed remaining
    hvalid hcoset hwidth hrow hstart
  · intro target hmem
    exact denseSuffixColumnTargetsProgram_bounds start
      system.1 target hmem
  · exact hsplit

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
