module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDenseClearCommonFactor
public import SymPlGH.Complexity.Structured.CappedThreadFold
public import SymPlGH.Complexity.Structured.FramedListPrefixRange

/-!
# Capped physical sweep of dense pivot-column row updates

The suffix target list comes from the existing physical row frames.
The one-step client applies the checked source-paid clearing row
program. A unary cap bounds every intermediate state in the standard
TM2 fold, and the exactness theorem states the required prefix bound.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev N_finiteNetworkCyclicSmithDenseClearRowSweep := natBitEncoding
abbrev NL_finiteNetworkCyclicSmithDenseClearRowSweep := listBitEncoding N_finiteNetworkCyclicSmithDenseClearRowSweep
abbrev Row_finiteNetworkCyclicSmithDenseClearRowSweep := prodBitEncoding NL_finiteNetworkCyclicSmithDenseClearRowSweep N_finiteNetworkCyclicSmithDenseClearRowSweep
abbrev Rows_finiteNetworkCyclicSmithDenseClearRowSweep := listBitEncoding Row_finiteNetworkCyclicSmithDenseClearRowSweep
noncomputable abbrev FiniteNetworkCyclicSmithDenseClearRowSweep.DenseEncoding :=
  prodBitEncoding unaryNatBitEncoding Rows_finiteNetworkCyclicSmithDenseClearRowSweep
open FiniteNetworkCyclicSmithDenseClearRowSweep
noncomputable abbrev State_finiteNetworkCyclicSmithDenseClearRowSweep :=
  prodBitEncoding N_finiteNetworkCyclicSmithDenseClearRowSweep DenseEncoding
abbrev FiniteNetworkCyclicSmithDenseClearRowSweep.Targets := listBitEncoding N_finiteNetworkCyclicSmithDenseClearRowSweep
noncomputable abbrev FiniteNetworkCyclicSmithDenseClearRowSweep.TargetsInput :=
  prodBitEncoding N_finiteNetworkCyclicSmithDenseClearRowSweep Rows_finiteNetworkCyclicSmithDenseClearRowSweep

/-- Source-paid row targets strictly after the pivot row. The
physical row frame determines the number of printed indices. -/
noncomputable def denseSuffixRowTargetsProgram :
    Program (ℕ × List (List ℕ × ℕ)) (List ℕ)
      TargetsInput Targets := by
  let start : Program _ ℕ TargetsInput N_finiteNetworkCyclicSmithDenseClearRowSweep :=
    projectFirst N_finiteNetworkCyclicSmithDenseClearRowSweep Rows_finiteNetworkCyclicSmithDenseClearRowSweep
  let rows : Program _ (List (List ℕ × ℕ)) TargetsInput Rows_finiteNetworkCyclicSmithDenseClearRowSweep :=
    projectSecond N_finiteNetworkCyclicSmithDenseClearRowSweep Rows_finiteNetworkCyclicSmithDenseClearRowSweep
  let count : Program _ ℕ TargetsInput N_finiteNetworkCyclicSmithDenseClearRowSweep :=
    (lengthFramedList Row_finiteNetworkCyclicSmithDenseClearRowSweep).comp rows
  let all : Program _ (List ℕ) TargetsInput Targets :=
    (framedPrefixRange Row_finiteNetworkCyclicSmithDenseClearRowSweep).comp (count.fanout rows)
  let next : Program _ ℕ TargetsInput N_finiteNetworkCyclicSmithDenseClearRowSweep :=
    add.comp (start.fanout (constant TargetsInput N_finiteNetworkCyclicSmithDenseClearRowSweep 1))
  exact (dropVariableFramedList N_finiteNetworkCyclicSmithDenseClearRowSweep).comp (next.fanout all)

/-- The row targets of the sweep are the rows after the pivot row. -/
@[simp] theorem denseSuffixRowTargetsProgram_run
    (start : ℕ) (rows : List (List ℕ × ℕ)) :
    denseSuffixRowTargetsProgram.run (start, rows) =
      (List.range rows.length).drop (start + 1) := by
  simp [denseSuffixRowTargetsProgram]

/-- Every row target of the sweep lies strictly between the pivot row and the number of rows. -/
theorem denseSuffixRowTargetsProgram_bounds
    (start : ℕ) (rows : List (List ℕ × ℕ))
    (target : ℕ)
    (hmem : target ∈
      denseSuffixRowTargetsProgram.run (start, rows)) :
    start < target ∧ target < rows.length := by
  rw [denseSuffixRowTargetsProgram_run] at hmem
  obtain ⟨index, hindex, hget⟩ :=
    List.getElem_of_mem hmem
  have hposition : start + 1 + index < rows.length := by
    simp only [List.length_drop, List.length_range] at hindex
    omega
  rw [List.getElem_drop, List.getElem_range] at hget
  omega

/-- One fold client retains the pivot index and overwrites only the
selected target row. -/
noncomputable def denseClearRowFoldStepProgram
    (p exponent : ℕ) :
    Program ((ℕ × DenseSystemWord) × ℕ)
      (ℕ × DenseSystemWord) (prodBitEncoding State_finiteNetworkCyclicSmithDenseClearRowSweep N_finiteNetworkCyclicSmithDenseClearRowSweep) State_finiteNetworkCyclicSmithDenseClearRowSweep := by
  let state : Program _ (ℕ × DenseSystemWord)
      (prodBitEncoding State_finiteNetworkCyclicSmithDenseClearRowSweep N_finiteNetworkCyclicSmithDenseClearRowSweep) State_finiteNetworkCyclicSmithDenseClearRowSweep :=
    projectFirst State_finiteNetworkCyclicSmithDenseClearRowSweep N_finiteNetworkCyclicSmithDenseClearRowSweep
  let target : Program _ ℕ (prodBitEncoding State_finiteNetworkCyclicSmithDenseClearRowSweep N_finiteNetworkCyclicSmithDenseClearRowSweep) N_finiteNetworkCyclicSmithDenseClearRowSweep :=
    projectSecond State_finiteNetworkCyclicSmithDenseClearRowSweep N_finiteNetworkCyclicSmithDenseClearRowSweep
  let start : Program _ ℕ (prodBitEncoding State_finiteNetworkCyclicSmithDenseClearRowSweep N_finiteNetworkCyclicSmithDenseClearRowSweep) N_finiteNetworkCyclicSmithDenseClearRowSweep :=
    (projectFirst N_finiteNetworkCyclicSmithDenseClearRowSweep DenseEncoding).comp state
  let system : Program _ DenseSystemWord
      (prodBitEncoding State_finiteNetworkCyclicSmithDenseClearRowSweep N_finiteNetworkCyclicSmithDenseClearRowSweep) DenseEncoding :=
    (projectSecond N_finiteNetworkCyclicSmithDenseClearRowSweep DenseEncoding).comp state
  let cleared : Program _ (ℕ × DenseSystemWord)
      (prodBitEncoding State_finiteNetworkCyclicSmithDenseClearRowSweep N_finiteNetworkCyclicSmithDenseClearRowSweep)
      (prodBitEncoding N_finiteNetworkCyclicSmithDenseClearRowSweep DenseEncoding) :=
    (denseClearRowAtProgram p exponent).comp
      (((start.fanout target).fanout system))
  exact start.fanout ((projectSecond N_finiteNetworkCyclicSmithDenseClearRowSweep DenseEncoding).comp cleared)

/-- On a valid physical target the fold client has the literal
one-row clearing output. -/
theorem denseClearRowFoldStepProgram_run
    (p exponent start target : ℕ)
    (system : DenseSystemWord)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hstart : start < system.2.length)
    (htarget : target < system.2.length)
    (hcolumn : start < system.1) :
    (denseClearRowFoldStepProgram p exponent).run
        ((start, system), target) =
      (start, (denseClearRowAt p exponent start target system).2) := by
  simp [denseClearRowFoldStepProgram,
    denseClearRowAtProgram_run p exponent start target
      system hvalid hstart htarget hcolumn]

/-- Total source-paid bounded fold over a supplied physical target
list. The reset state is reached only when the unary cap is exceeded. -/
noncomputable def denseClearRowCappedFoldProgram
    (p exponent : ℕ) :
    Program ((ℕ × (ℕ × DenseSystemWord)) × List ℕ)
      (ℕ × (ℕ × DenseSystemWord))
      (inputEncoding (cappedThreadStateEncoding State_finiteNetworkCyclicSmithDenseClearRowSweep) N_finiteNetworkCyclicSmithDenseClearRowSweep)
      (cappedThreadStateEncoding State_finiteNetworkCyclicSmithDenseClearRowSweep) :=
  cappedThreadFold State_finiteNetworkCyclicSmithDenseClearRowSweep N_finiteNetworkCyclicSmithDenseClearRowSweep
    (denseClearRowFoldStepProgram p exponent)
    (0, (0, []))

/-- The capped physical fold agrees with the ordinary sequence of
source-paid row operations whenever all displayed prefixes fit. -/
theorem denseClearRowCappedFoldProgram_exact
    (p exponent cap start : ℕ)
    (system : DenseSystemWord) (targets : List ℕ)
    (hprefix : ∀ consumed remaining,
      targets = consumed ++ remaining →
      State_finiteNetworkCyclicSmithDenseClearRowSweep.size
        (stateAfter (denseClearRowFoldStepProgram p exponent).run
          (start, system) consumed) ≤ cap) :
    (denseClearRowCappedFoldProgram p exponent).run
        ((cap, (start, system)), targets) =
      (cap, foldWords (denseClearRowFoldStepProgram p exponent).run
        ((start, system), targets)) :=
  cappedThreadFold_run_of_prefixBound State_finiteNetworkCyclicSmithDenseClearRowSweep N_finiteNetworkCyclicSmithDenseClearRowSweep
    (denseClearRowFoldStepProgram p exponent)
    (0, (0, [])) (start, system) cap targets hprefix

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
