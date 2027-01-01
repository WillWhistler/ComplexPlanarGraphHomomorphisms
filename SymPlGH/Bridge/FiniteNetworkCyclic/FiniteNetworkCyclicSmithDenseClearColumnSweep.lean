module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDenseClearRowSweepSourceProgram
public import SymPlGH.Complexity.Structured.UnaryRange

/-!
# Capped physical sweep of dense pivot-row column updates

The unary declared width prints exactly the suffix column indices.
Each fold state contains the dense matrix and a framed coset. A
source-paid one-column operation changes both using the same scalar.
The unary cap protects every intermediate complete state.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev N_finiteNetworkCyclicSmithDenseClearColumnSweep := natBitEncoding
abbrev NL_finiteNetworkCyclicSmithDenseClearColumnSweep := listBitEncoding N_finiteNetworkCyclicSmithDenseClearColumnSweep
abbrev Row_finiteNetworkCyclicSmithDenseClearColumnSweep := prodBitEncoding NL_finiteNetworkCyclicSmithDenseClearColumnSweep N_finiteNetworkCyclicSmithDenseClearColumnSweep
abbrev Rows_finiteNetworkCyclicSmithDenseClearColumnSweep := listBitEncoding Row_finiteNetworkCyclicSmithDenseClearColumnSweep
noncomputable abbrev FiniteNetworkCyclicSmithDenseClearColumnSweep.DenseEncoding :=
  prodBitEncoding unaryNatBitEncoding Rows_finiteNetworkCyclicSmithDenseClearColumnSweep
open FiniteNetworkCyclicSmithDenseClearColumnSweep
noncomputable abbrev FiniteNetworkCyclicSmithDenseClearColumnSweep.PairEncoding :=
  prodBitEncoding DenseEncoding cosetEncoding
noncomputable abbrev State_finiteNetworkCyclicSmithDenseClearColumnSweep :=
  prodBitEncoding N_finiteNetworkCyclicSmithDenseClearColumnSweep PairEncoding
abbrev FiniteNetworkCyclicSmithDenseClearColumnSweep.Targets := listBitEncoding N_finiteNetworkCyclicSmithDenseClearColumnSweep
noncomputable abbrev FiniteNetworkCyclicSmithDenseClearColumnSweep.TargetsInput :=
  prodBitEncoding N_finiteNetworkCyclicSmithDenseClearColumnSweep unaryNatBitEncoding

/-- The declared dimension is unary in the source; the start index
only discards a prefix of that physically paid range. -/
noncomputable def denseSuffixColumnTargetsProgram :
    Program (ℕ × ℕ) (List ℕ) TargetsInput Targets := by
  let start : Program _ ℕ TargetsInput N_finiteNetworkCyclicSmithDenseClearColumnSweep :=
    projectFirst N_finiteNetworkCyclicSmithDenseClearColumnSweep unaryNatBitEncoding
  let width : Program _ ℕ TargetsInput unaryNatBitEncoding :=
    projectSecond N_finiteNetworkCyclicSmithDenseClearColumnSweep unaryNatBitEncoding
  let all : Program _ (List ℕ) TargetsInput Targets :=
    unaryRange.comp width
  let next : Program _ ℕ TargetsInput N_finiteNetworkCyclicSmithDenseClearColumnSweep :=
    add.comp (start.fanout
      (constant TargetsInput N_finiteNetworkCyclicSmithDenseClearColumnSweep 1))
  exact (dropVariableFramedList N_finiteNetworkCyclicSmithDenseClearColumnSweep).comp (next.fanout all)

/-- The suffix column targets program lists the columns after the start. -/
@[simp] theorem denseSuffixColumnTargetsProgram_run
    (start width : ℕ) :
    denseSuffixColumnTargetsProgram.run (start, width) =
      (List.range width).drop (start + 1) := by
  simp [denseSuffixColumnTargetsProgram]

/-- Every column target of the sweep lies strictly between the pivot column and the width. -/
theorem denseSuffixColumnTargetsProgram_bounds
    (start width target : ℕ)
    (hmem : target ∈
      denseSuffixColumnTargetsProgram.run (start, width)) :
    start < target ∧ target < width := by
  rw [denseSuffixColumnTargetsProgram_run] at hmem
  obtain ⟨index, hindex, hget⟩ :=
    List.getElem_of_mem hmem
  have hposition : start + 1 + index < width := by
    simp only [List.length_drop, List.length_range] at hindex
    omega
  rw [List.getElem_drop, List.getElem_range] at hget
  omega

/-- The column targets of the sweep are distinct. -/
theorem denseSuffixColumnTargetsProgram_nodup
    (start width : ℕ) :
    (denseSuffixColumnTargetsProgram.run (start, width)).Nodup := by
  rw [denseSuffixColumnTargetsProgram_run]
  exact (List.drop_sublist _ _).nodup List.nodup_range

/-- One column/coset fold client retains the pivot position while
passing the paired matrix and coset through the checked step. -/
noncomputable def denseClearColumnFoldStepProgram
    (p exponent : ℕ) :
    Program ((ℕ × (DenseSystemWord × CosetWord)) × ℕ)
      (ℕ × (DenseSystemWord × CosetWord))
      (prodBitEncoding State_finiteNetworkCyclicSmithDenseClearColumnSweep N_finiteNetworkCyclicSmithDenseClearColumnSweep) State_finiteNetworkCyclicSmithDenseClearColumnSweep := by
  let state : Program _ (ℕ × (DenseSystemWord × CosetWord))
      (prodBitEncoding State_finiteNetworkCyclicSmithDenseClearColumnSweep N_finiteNetworkCyclicSmithDenseClearColumnSweep) State_finiteNetworkCyclicSmithDenseClearColumnSweep :=
    projectFirst State_finiteNetworkCyclicSmithDenseClearColumnSweep N_finiteNetworkCyclicSmithDenseClearColumnSweep
  let target : Program _ ℕ (prodBitEncoding State_finiteNetworkCyclicSmithDenseClearColumnSweep N_finiteNetworkCyclicSmithDenseClearColumnSweep) N_finiteNetworkCyclicSmithDenseClearColumnSweep :=
    projectSecond State_finiteNetworkCyclicSmithDenseClearColumnSweep N_finiteNetworkCyclicSmithDenseClearColumnSweep
  let start : Program _ ℕ (prodBitEncoding State_finiteNetworkCyclicSmithDenseClearColumnSweep N_finiteNetworkCyclicSmithDenseClearColumnSweep) N_finiteNetworkCyclicSmithDenseClearColumnSweep :=
    (projectFirst N_finiteNetworkCyclicSmithDenseClearColumnSweep PairEncoding).comp state
  let pair : Program _ (DenseSystemWord × CosetWord)
      (prodBitEncoding State_finiteNetworkCyclicSmithDenseClearColumnSweep N_finiteNetworkCyclicSmithDenseClearColumnSweep) PairEncoding :=
    (projectSecond N_finiteNetworkCyclicSmithDenseClearColumnSweep PairEncoding).comp state
  let changed : Program _ (ℕ × (DenseSystemWord × CosetWord))
      (prodBitEncoding State_finiteNetworkCyclicSmithDenseClearColumnSweep N_finiteNetworkCyclicSmithDenseClearColumnSweep)
      (prodBitEncoding N_finiteNetworkCyclicSmithDenseClearColumnSweep PairEncoding) :=
    (denseClearColumnCosetStepProgram p exponent).comp
      (((start.fanout target).fanout pair))
  exact start.fanout ((projectSecond N_finiteNetworkCyclicSmithDenseClearColumnSweep PairEncoding).comp changed)

/-- On a valid matrix and physical target column, the client
returns the exact coefficient update and inverse-shear coset word. -/
theorem denseClearColumnFoldStepProgram_run
    (p exponent start target : ℕ)
    (system : DenseSystemWord) (coset : CosetWord)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hrow : start < system.2.length)
    (hsource : start < system.1)
    (htarget : target < system.1) :
    (denseClearColumnFoldStepProgram p exponent).run
        ((start, (system, coset)), target) =
      (start, ((denseClearColumnAt p exponent start target system).2,
        (cyclicColumnBackwardCosetProgram (p ^ exponent)).run
          ((((denseClearColumnAt p exponent start target system).1,
            start), target), coset))) := by
  simp [denseClearColumnFoldStepProgram,
    denseClearColumnCosetStepProgram_run p exponent start target
      system coset hvalid hrow hsource htarget]

/-- Total standard-TM2 fold with a source-supplied unary payload cap. -/
noncomputable def denseClearColumnCappedFoldProgram
    (p exponent : ℕ) :
    Program ((ℕ × (ℕ × (DenseSystemWord × CosetWord))) × List ℕ)
      (ℕ × (ℕ × (DenseSystemWord × CosetWord)))
      (inputEncoding (cappedThreadStateEncoding State_finiteNetworkCyclicSmithDenseClearColumnSweep) N_finiteNetworkCyclicSmithDenseClearColumnSweep)
      (cappedThreadStateEncoding State_finiteNetworkCyclicSmithDenseClearColumnSweep) :=
  cappedThreadFold State_finiteNetworkCyclicSmithDenseClearColumnSweep N_finiteNetworkCyclicSmithDenseClearColumnSweep
    (denseClearColumnFoldStepProgram p exponent)
    (0, ((0, []), (0, ([], []))))

/-- The capped column clearing fold computes the cleared system and coset. -/
theorem denseClearColumnCappedFoldProgram_exact
    (p exponent cap start : ℕ)
    (system : DenseSystemWord) (coset : CosetWord)
    (targets : List ℕ)
    (hprefix : ∀ consumed remaining,
      targets = consumed ++ remaining →
      State_finiteNetworkCyclicSmithDenseClearColumnSweep.size
        (stateAfter (denseClearColumnFoldStepProgram p exponent).run
          (start, (system, coset)) consumed) ≤ cap) :
    (denseClearColumnCappedFoldProgram p exponent).run
        ((cap, (start, (system, coset))), targets) =
      (cap, foldWords (denseClearColumnFoldStepProgram p exponent).run
        ((start, (system, coset)), targets)) :=
  cappedThreadFold_run_of_prefixBound State_finiteNetworkCyclicSmithDenseClearColumnSweep N_finiteNetworkCyclicSmithDenseClearColumnSweep
    (denseClearColumnFoldStepProgram p exponent)
    (0, ((0, []), (0, ([], []))))
      (start, (system, coset)) cap targets hprefix

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
