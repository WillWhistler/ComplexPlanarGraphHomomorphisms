module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicDenseDiagonalExtractProgram
public import SymPlGH.Complexity.Structured.FramedListAllBool
public import SymPlGH.Complexity.Structured.FramedListEnumerate

/-!
# Physical zero-tail check for a rectangular diagonal system

Every physical row is numbered by its frame. Beyond the declared
variable width, its target must be zero. The row frames pay for the
complete scan, including rows beyond the width.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev FiniteNetworkCyclicDenseDiagonalZeroTailProgram.N := natBitEncoding
open FiniteNetworkCyclicDenseDiagonalZeroTailProgram
abbrev FiniteNetworkCyclicDenseDiagonalZeroTailProgram.NL := listBitEncoding N
abbrev FiniteNetworkCyclicDenseDiagonalZeroTailProgram.DenseRow := prodBitEncoding NL N
abbrev FiniteNetworkCyclicDenseDiagonalZeroTailProgram.DenseRows := listBitEncoding DenseRow
abbrev FiniteNetworkCyclicDenseDiagonalZeroTailProgram.SystemEncoding :=
  prodBitEncoding unaryNatBitEncoding DenseRows
abbrev FiniteNetworkCyclicDenseDiagonalZeroTailProgram.NumberedRow := prodBitEncoding N DenseRow

/-- Check the target of a numbered row when it lies beyond the
declared variable width. -/
noncomputable def denseZeroTailEntryProgram :
    Program (ℕ × (ℕ × (List ℕ × ℕ))) Bool
      (prodBitEncoding unaryNatBitEncoding NumberedRow)
      boolBitEncoding := by
  let I := prodBitEncoding unaryNatBitEncoding NumberedRow
  let width : Program _ ℕ I unaryNatBitEncoding :=
    projectFirst unaryNatBitEncoding NumberedRow
  let numbered : Program _ (ℕ × (List ℕ × ℕ)) I NumberedRow :=
    projectSecond unaryNatBitEncoding NumberedRow
  let index : Program _ ℕ I N :=
    (projectFirst N DenseRow).comp numbered
  let row : Program _ (List ℕ × ℕ) I DenseRow :=
    (projectSecond N DenseRow).comp numbered
  let target : Program _ ℕ I N :=
    (projectSecond NL N).comp row
  let widthBinary : Program _ ℕ I N := unaryToBinary.comp width
  let inside : Program _ Bool I boolBitEncoding :=
    lessThan.comp (index.fanout widthBinary)
  let zero : Program _ ℕ I N := constant I N 0
  let targetZero : Program _ Bool I boolBitEncoding :=
    equal.comp (target.fanout zero)
  let either : Program (Bool × Bool) Bool
      (prodBitEncoding boolBitEncoding boolBitEncoding)
      boolBitEncoding :=
    ofFiniteDomain
      (prodBitEncoding boolBitEncoding boolBitEncoding)
      boolBitEncoding (fun pair => pair.1 || pair.2)
  exact either.comp (inside.fanout targetZero)

/-- The zero tail test accepts rows within the width or with zero target. -/
@[simp] theorem denseZeroTailEntryProgram_run
    (width index : ℕ) (row : List ℕ × ℕ) :
    denseZeroTailEntryProgram.run (width, (index, row)) =
      (decide (index < width) || decide (row.2 = 0)) := by
  simp [denseZeroTailEntryProgram]

/-- Scan every physical row in standard TM2 polynomial time. -/
noncomputable def denseDiagonalZeroTailProgram :
    Program DenseSystemWord Bool SystemEncoding boolBitEncoding := by
  let width : Program _ ℕ SystemEncoding unaryNatBitEncoding :=
    projectFirst unaryNatBitEncoding DenseRows
  let rows : Program _ (List (List ℕ × ℕ)) SystemEncoding DenseRows :=
    projectSecond unaryNatBitEncoding DenseRows
  let numbered : Program _ (List (ℕ × (List ℕ × ℕ)))
      SystemEncoding (listBitEncoding NumberedRow) :=
    (enumerateFramedList DenseRow).comp rows
  exact allBoolFramedListProgram.comp
    ((retainedWordRow denseZeroTailEntryProgram).comp
      (width.fanout numbered))

/-- The zero tail check succeeds exactly when the equations beyond the diagonal have zero target. -/
theorem denseDiagonalZeroTailProgram_run_iff
    (system : DenseSystemWord) :
    denseDiagonalZeroTailProgram.run system = true ↔
      DenseDiagonalZeroTail system := by
  rw [denseDiagonalZeroTailProgram]
  simp only [Program.comp_run, retainedWordRow_run,
    enumerateFramedList_run, Program.fanout_run,
    projectFirst_run, projectSecond_run]
  rw [allBoolFramedListProgram_eq_true_iff]
  constructor
  · intro hall rowIndex hrow hlarge
    have hmem : (rowIndex, system.2[rowIndex]) ∈
        system.2.mapIdx (fun index row => (index, row)) :=
      List.mem_mapIdx.mpr ⟨rowIndex, hrow, rfl⟩
    have h := hall _ (List.mem_map.mpr ⟨_, hmem, rfl⟩)
    rw [denseZeroTailEntryProgram_run] at h
    simp [Nat.not_lt.mpr hlarge] at h
    exact h
  · intro htail value hvalue
    obtain ⟨numberedRow, hmem, rfl⟩ := List.mem_map.mp hvalue
    obtain ⟨rowIndex, hrow, rfl⟩ := List.mem_mapIdx.mp hmem
    by_cases hinside : rowIndex < system.1
    · rw [denseZeroTailEntryProgram_run]
      simp [hinside]
    · have hzero := htail rowIndex hrow (Nat.le_of_not_gt hinside)
      rw [denseZeroTailEntryProgram_run]
      simp [hinside, hzero]

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
