module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDensePivotStepNoPivotAdvance
public import SymPlGH.Complexity.Structured.FramedListPrefixRange
public import SymPlGH.Complexity.Structured.UnaryConversion
public import SymPlGH.Complexity.Structured.Natural

/-!
# Source-paid schedule and client for a rectangular Smith pivot fold

The schedule contains exactly the physical indices below the shorter
matrix dimension. Its length is paid by the unary width and framed
row list. Each client call runs one checked pivot step and advances
the binary processed-position counter.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev N_finiteNetworkCyclicSmithDensePivotFoldClient := natBitEncoding
abbrev NL_finiteNetworkCyclicSmithDensePivotFoldClient := listBitEncoding N_finiteNetworkCyclicSmithDensePivotFoldClient
abbrev Row_finiteNetworkCyclicSmithDensePivotFoldClient := prodBitEncoding NL_finiteNetworkCyclicSmithDensePivotFoldClient N_finiteNetworkCyclicSmithDensePivotFoldClient
abbrev Rows_finiteNetworkCyclicSmithDensePivotFoldClient := listBitEncoding Row_finiteNetworkCyclicSmithDensePivotFoldClient
noncomputable abbrev FiniteNetworkCyclicSmithDensePivotFoldClient.DenseEncoding :=
  prodBitEncoding unaryNatBitEncoding Rows_finiteNetworkCyclicSmithDensePivotFoldClient
open FiniteNetworkCyclicSmithDensePivotFoldClient
noncomputable abbrev FiniteNetworkCyclicSmithDensePivotFoldClient.PairEncoding :=
  prodBitEncoding DenseEncoding cosetEncoding
noncomputable abbrev FiniteNetworkCyclicSmithDensePivotFoldClient.StateEncoding :=
  prodBitEncoding N_finiteNetworkCyclicSmithDensePivotFoldClient PairEncoding
abbrev FiniteNetworkCyclicSmithDensePivotFoldClient.Selection :=
  prodBitEncoding N_finiteNetworkCyclicSmithDensePivotFoldClient (prodBitEncoding N_finiteNetworkCyclicSmithDensePivotFoldClient (prodBitEncoding N_finiteNetworkCyclicSmithDensePivotFoldClient N_finiteNetworkCyclicSmithDensePivotFoldClient))

/-- Enumerate precisely the positions below both the unary width
and the physical row count. -/
noncomputable def densePivotScheduleProgram :
    Program DenseSystemWord (List ℕ)
      DenseEncoding (listBitEncoding N_finiteNetworkCyclicSmithDensePivotFoldClient) := by
  let width : Program _ ℕ DenseEncoding unaryNatBitEncoding :=
    projectFirst unaryNatBitEncoding Rows_finiteNetworkCyclicSmithDensePivotFoldClient
  let rows : Program _ (List (List ℕ × ℕ)) DenseEncoding Rows_finiteNetworkCyclicSmithDensePivotFoldClient :=
    projectSecond unaryNatBitEncoding Rows_finiteNetworkCyclicSmithDensePivotFoldClient
  exact (framedPrefixRange Row_finiteNetworkCyclicSmithDensePivotFoldClient).comp
    (((unaryToBinary).comp width).fanout rows)

/-- The pivot schedule lists the indices below the smaller of the width and the number of rows. -/
@[simp] theorem densePivotScheduleProgram_run
    (system : DenseSystemWord) :
    densePivotScheduleProgram.run system =
      List.range (min system.1 system.2.length) := by
  rcases system with ⟨width, rows⟩
  simp [densePivotScheduleProgram]

/-- One standard-TM2 client consumes one framed schedule entry,
runs the selected pivot step, and increments the processed index. -/
noncomputable def densePivotFoldClientProgram
    (p exponent : ℕ) :
    Program ((ℕ × (DenseSystemWord × CosetWord)) × ℕ)
      (ℕ × (DenseSystemWord × CosetWord))
      (prodBitEncoding StateEncoding N_finiteNetworkCyclicSmithDensePivotFoldClient) StateEncoding := by
  let state : Program _ (ℕ × (DenseSystemWord × CosetWord))
      (prodBitEncoding StateEncoding N_finiteNetworkCyclicSmithDensePivotFoldClient) StateEncoding :=
    projectFirst StateEncoding N_finiteNetworkCyclicSmithDensePivotFoldClient
  let current : Program _ ℕ
      (prodBitEncoding StateEncoding N_finiteNetworkCyclicSmithDensePivotFoldClient) N_finiteNetworkCyclicSmithDensePivotFoldClient :=
    (projectFirst N_finiteNetworkCyclicSmithDensePivotFoldClient PairEncoding).comp state
  let changed : Program _
      ((ℕ × (ℕ × (ℕ × ℕ))) ×
        (DenseSystemWord × CosetWord))
      (prodBitEncoding StateEncoding N_finiteNetworkCyclicSmithDensePivotFoldClient)
      (prodBitEncoding Selection PairEncoding) :=
    (densePivotStepProgram p exponent).comp state
  let nextPair : Program _ (DenseSystemWord × CosetWord)
      (prodBitEncoding StateEncoding N_finiteNetworkCyclicSmithDensePivotFoldClient) PairEncoding :=
    (projectSecond Selection PairEncoding).comp changed
  exact ((successor.comp current).fanout nextPair)

/-- The pivot fold client program computes one fold step. -/
@[simp] theorem densePivotFoldClientProgram_run
    (p exponent start : ℕ)
    (system : DenseSystemWord) (coset : CosetWord)
    (entry : ℕ) :
    (densePivotFoldClientProgram p exponent).run
      ((start, (system, coset)), entry) =
        (start + 1, ((densePivotStepProgram p exponent).run
          (start, (system, coset))).2) := by
  simp [densePivotFoldClientProgram]

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
