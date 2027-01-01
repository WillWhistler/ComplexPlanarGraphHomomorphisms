module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDensePivotSelectorCorrect
public import SymPlGH.Complexity.Structured.NatFramedListSwap
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.List.FinRange

/-!
# Source-paid swap of two dense cyclic columns

The column indices are binary source fields. Each physically framed
coefficient row is passed through the checked natural-list swap;
the right-hand side and unary dimension are copied unchanged.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev N_finiteNetworkCyclicSmithDenseColumnSwap := natBitEncoding
abbrev NL_finiteNetworkCyclicSmithDenseColumnSwap := listBitEncoding N_finiteNetworkCyclicSmithDenseColumnSwap
abbrev Row_finiteNetworkCyclicSmithDenseColumnSwap := prodBitEncoding NL_finiteNetworkCyclicSmithDenseColumnSwap N_finiteNetworkCyclicSmithDenseColumnSwap
abbrev Rows_finiteNetworkCyclicSmithDenseColumnSwap := listBitEncoding Row_finiteNetworkCyclicSmithDenseColumnSwap
abbrev FiniteNetworkCyclicSmithDenseColumnSwap.Control := prodBitEncoding N_finiteNetworkCyclicSmithDenseColumnSwap N_finiteNetworkCyclicSmithDenseColumnSwap
open FiniteNetworkCyclicSmithDenseColumnSwap
abbrev FiniteNetworkCyclicSmithDenseColumnSwap.RowInput := prodBitEncoding Control Row_finiteNetworkCyclicSmithDenseColumnSwap
abbrev FiniteNetworkCyclicSmithDenseColumnSwap.RowsInput := prodBitEncoding Control Rows_finiteNetworkCyclicSmithDenseColumnSwap
noncomputable abbrev FiniteNetworkCyclicSmithDenseColumnSwap.DenseEncoding :=
  prodBitEncoding unaryNatBitEncoding Rows_finiteNetworkCyclicSmithDenseColumnSwap
noncomputable abbrev Input_finiteNetworkCyclicSmithDenseColumnSwap :=
  prodBitEncoding Control DenseEncoding

/-- Swap two columns of a dense row. -/
noncomputable def denseSwapColumnRow (first second : ℕ)
    (row : List ℕ × ℕ) : List ℕ × ℕ :=
  (swapNatFramedList.run ((first, second), row.1), row.2)

/-- Swap two columns in every row of a dense system. -/
noncomputable def denseSwapColumnSystem (first second : ℕ)
    (system : DenseSystemWord) : DenseSystemWord :=
  (system.1, system.2.map (denseSwapColumnRow first second))

/-- The polynomial-time program sending `((first, second), row)` to `denseSwapColumnRow first
    second row`. -/
noncomputable def denseSwapColumnRowProgram :
    Program ((ℕ × ℕ) × (List ℕ × ℕ))
      (List ℕ × ℕ) RowInput Row_finiteNetworkCyclicSmithDenseColumnSwap := by
  let control : Program _ (ℕ × ℕ) RowInput Control :=
    projectFirst Control Row_finiteNetworkCyclicSmithDenseColumnSwap
  let row : Program _ (List ℕ × ℕ) RowInput Row_finiteNetworkCyclicSmithDenseColumnSwap :=
    projectSecond Control Row_finiteNetworkCyclicSmithDenseColumnSwap
  let coefficients : Program _ (List ℕ) RowInput NL_finiteNetworkCyclicSmithDenseColumnSwap :=
    (projectFirst NL_finiteNetworkCyclicSmithDenseColumnSwap N_finiteNetworkCyclicSmithDenseColumnSwap).comp row
  let rhs : Program _ ℕ RowInput N_finiteNetworkCyclicSmithDenseColumnSwap :=
    (projectSecond NL_finiteNetworkCyclicSmithDenseColumnSwap N_finiteNetworkCyclicSmithDenseColumnSwap).comp row
  exact (swapNatFramedList.comp
    (control.fanout coefficients)).fanout rhs

/-- The column swap program swaps two columns of a row. -/
@[simp] theorem denseSwapColumnRowProgram_run
    (first second : ℕ) (row : List ℕ × ℕ) :
    denseSwapColumnRowProgram.run ((first, second), row) =
      denseSwapColumnRow first second row := by
  simp [denseSwapColumnRowProgram, denseSwapColumnRow]

/-- The polynomial-time program sending `((first, second), rows)` to `rows.map (denseSwapColumnRow
    first second)`. -/
noncomputable def denseSwapColumnRowsProgram :
    Program ((ℕ × ℕ) × List (List ℕ × ℕ))
      (List (List ℕ × ℕ)) RowsInput Rows_finiteNetworkCyclicSmithDenseColumnSwap :=
  retainedWordRow denseSwapColumnRowProgram

/-- The column swap program swaps two columns of each row. -/
@[simp] theorem denseSwapColumnRowsProgram_run
    (first second : ℕ) (rows : List (List ℕ × ℕ)) :
    denseSwapColumnRowsProgram.run ((first, second), rows) =
      rows.map (denseSwapColumnRow first second) := by
  simp [denseSwapColumnRowsProgram]

/-- The polynomial-time program sending `((first, second), system)` to `denseSwapColumnSystem first
    second system`. -/
noncomputable def denseSwapColumnSystemProgram :
    Program ((ℕ × ℕ) × DenseSystemWord)
      DenseSystemWord Input_finiteNetworkCyclicSmithDenseColumnSwap DenseEncoding := by
  let control : Program _ (ℕ × ℕ) Input_finiteNetworkCyclicSmithDenseColumnSwap Control :=
    projectFirst Control DenseEncoding
  let system : Program _ DenseSystemWord Input_finiteNetworkCyclicSmithDenseColumnSwap DenseEncoding :=
    projectSecond Control DenseEncoding
  let count : Program _ ℕ Input_finiteNetworkCyclicSmithDenseColumnSwap unaryNatBitEncoding :=
    (projectFirst unaryNatBitEncoding Rows_finiteNetworkCyclicSmithDenseColumnSwap).comp system
  let rows : Program _ (List (List ℕ × ℕ)) Input_finiteNetworkCyclicSmithDenseColumnSwap Rows_finiteNetworkCyclicSmithDenseColumnSwap :=
    (projectSecond unaryNatBitEncoding Rows_finiteNetworkCyclicSmithDenseColumnSwap).comp system
  exact count.fanout
    (denseSwapColumnRowsProgram.comp (control.fanout rows))

/-- The column swap program swaps two columns of a dense system. -/
@[simp] theorem denseSwapColumnSystemProgram_run
    (first second : ℕ) (system : DenseSystemWord) :
    denseSwapColumnSystemProgram.run ((first, second), system) =
      denseSwapColumnSystem first second system := by
  simp [denseSwapColumnSystemProgram, denseSwapColumnSystem]

/-- An in-range natural-list swap is a permutation of the source
coefficient frames. -/
theorem swapNatFramedList_perm
    (firstIndex secondIndex : ℕ) (values : List ℕ)
    (hfirst : firstIndex < values.length)
    (hsecond : secondIndex < values.length) :
    (swapNatFramedList.run
      ((firstIndex, secondIndex), values)).Perm values := by
  let first : Fin values.length := ⟨firstIndex, hfirst⟩
  let second : Fin values.length := ⟨secondIndex, hsecond⟩
  let swap : Equiv.Perm (Fin values.length) :=
    Equiv.swap first second
  have hprinted :
      swapNatFramedList.run ((firstIndex, secondIndex), values) =
        List.ofFn (fun index : Fin values.length =>
          values.get (swap index)) := by
    rw [swapNatFramedList_run, List.mapIdx_eq_ofFn]
    apply List.ofFn_inj.mpr
    funext index
    by_cases hfirstIndex : index.val = firstIndex
    · have hindex : index = first := Fin.ext hfirstIndex
      rw [ite_eq_left hfirstIndex]
      have hswap : swap index = second := by
        simp [swap, hindex]
      rw [hswap]
      rw [List.getElem?_eq_getElem hsecond, Option.getD_some,
        List.get_eq_getElem]
    · by_cases hsecondIndex : index.val = secondIndex
      · have hindex : index = second := Fin.ext hsecondIndex
        rw [ite_eq_right hfirstIndex, ite_eq_left hsecondIndex]
        have hne : second ≠ first := by
          intro heq
          exact hfirstIndex (congrArg Fin.val (hindex.trans heq))
        have hswap : swap index = first := by
          simp [swap, hindex]
        rw [hswap]
        rw [List.getElem?_eq_getElem hfirst, Option.getD_some,
          List.get_eq_getElem]
      · rw [ite_eq_right hfirstIndex, ite_eq_right hsecondIndex]
        have hnefirst : index ≠ first := by
          intro heq
          exact hfirstIndex (congrArg Fin.val heq)
        have hnesecond : index ≠ second := by
          intro heq
          exact hsecondIndex (congrArg Fin.val heq)
        have hswap : swap index = index := by
          simp [swap, Equiv.swap_apply_def, hnefirst, hnesecond]
        rw [hswap]
  rw [hprinted]
  simpa only [Function.comp_def, List.ofFn_get] using
    swap.ofFn_comp_perm values.get

/-- Swapping two declared columns preserves every row width and
canonical coefficient bound. -/
theorem denseSwapColumnSystem_valid
    (modulus first second : ℕ)
    (system : DenseSystemWord)
    (hvalid : DenseSystemValid modulus system)
    (hfirst : first < system.1)
    (hsecond : second < system.1) :
    DenseSystemValid modulus
      (denseSwapColumnSystem first second system) := by
  refine ⟨hvalid.1, ?_⟩
  intro changed hchanged
  obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hchanged
  have hr := hvalid.2 row hrow
  have hfirstRow : first < row.1.length := by
    rw [hr.1]
    exact hfirst
  have hsecondRow : second < row.1.length := by
    rw [hr.1]
    exact hsecond
  have hperm := swapNatFramedList_perm first second row.1
    hfirstRow hsecondRow
  change (denseSwapColumnRow first second row).1.length =
      system.1 ∧
    (denseSwapColumnRow first second row).2 < modulus ∧
    ∀ coefficient ∈
      (denseSwapColumnRow first second row).1,
        coefficient < modulus
  refine ⟨?_, hr.2.1, ?_⟩
  · simpa [denseSwapColumnRow] using
      (hperm.length_eq.trans hr.1)
  · intro coefficient hcoefficient
    exact hr.2.2 coefficient
      (hperm.mem_iff.mp
        (by simpa [denseSwapColumnRow] using hcoefficient))

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
