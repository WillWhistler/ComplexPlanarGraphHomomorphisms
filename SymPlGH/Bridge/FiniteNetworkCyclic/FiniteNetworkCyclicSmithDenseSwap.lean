module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDenseScale
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.List.FinRange

/-!
# Source-paid swap of two dense cyclic rows

Two binary source indices select framed rows. An indexed pass copies
the selected rows into each other's positions. In-range indices yield
a permutation, including when the indices coincide.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev FiniteNetworkCyclicSmithDenseSwap.N := natBitEncoding
open FiniteNetworkCyclicSmithDenseSwap
abbrev FiniteNetworkCyclicSmithDenseSwap.NL := listBitEncoding N
abbrev FiniteNetworkCyclicSmithDenseSwap.Row := prodBitEncoding NL N
abbrev FiniteNetworkCyclicSmithDenseSwap.Rows := listBitEncoding Row
abbrev FiniteNetworkCyclicSmithDenseSwap.Control := prodBitEncoding N N
abbrev FiniteNetworkCyclicSmithDenseSwap.Indexed := prodBitEncoding N Row
abbrev FiniteNetworkCyclicSmithDenseSwap.Selected := prodBitEncoding N Row
abbrev FiniteNetworkCyclicSmithDenseSwap.Retained := prodBitEncoding Selected Selected
abbrev FiniteNetworkCyclicSmithDenseSwap.Cell := prodBitEncoding Retained Indexed
abbrev FiniteNetworkCyclicSmithDenseSwap.RowInput := prodBitEncoding Control Rows
noncomputable abbrev FiniteNetworkCyclicSmithDenseSwap.DenseEncoding :=
  prodBitEncoding unaryNatBitEncoding Rows
noncomputable abbrev FiniteNetworkCyclicSmithDenseSwap.SystemInput :=
  prodBitEncoding Control DenseEncoding

/-- Total numeric swap; missing selected rows default to an empty
zero row, and only physical positions are printed. -/
def denseSwapSystem (first second : ℕ)
    (system : DenseSystemWord) : DenseSystemWord :=
  (system.1,
    system.2.mapIdx fun index row =>
      if index = first then
        system.2[second]?.getD ([], 0)
      else if index = second then
        system.2[first]?.getD ([], 0)
      else row)

/-- The retained rows supply both replacement words. -/
noncomputable def denseSwapCellProgram :
    Program (((ℕ × (List ℕ × ℕ)) ×
      (ℕ × (List ℕ × ℕ))) ×
      (ℕ × (List ℕ × ℕ)))
      (List ℕ × ℕ) Cell Row := by
  let retained : Program _ ((ℕ × (List ℕ × ℕ)) ×
      (ℕ × (List ℕ × ℕ))) Cell Retained :=
    projectFirst Retained Indexed
  let indexed : Program _ (ℕ × (List ℕ × ℕ)) Cell Indexed :=
    projectSecond Retained Indexed
  let first : Program _ (ℕ × (List ℕ × ℕ)) Cell Selected :=
    (projectFirst Selected Selected).comp retained
  let second : Program _ (ℕ × (List ℕ × ℕ)) Cell Selected :=
    (projectSecond Selected Selected).comp retained
  let firstIndex : Program _ ℕ Cell N :=
    (projectFirst N Row).comp first
  let secondIndex : Program _ ℕ Cell N :=
    (projectFirst N Row).comp second
  let firstRow : Program _ (List ℕ × ℕ) Cell Row :=
    (projectSecond N Row).comp first
  let secondRow : Program _ (List ℕ × ℕ) Cell Row :=
    (projectSecond N Row).comp second
  let index : Program _ ℕ Cell N :=
    (projectFirst N Row).comp indexed
  let row : Program _ (List ℕ × ℕ) Cell Row :=
    (projectSecond N Row).comp indexed
  let chooseSecond : Program _ Bool Cell boolBitEncoding :=
    equal.comp (index.fanout secondIndex)
  let secondCase : Program _ (List ℕ × ℕ) Cell Row :=
    (selectByBool Row).comp
      (chooseSecond.fanout (firstRow.fanout row))
  let chooseFirst : Program _ Bool Cell boolBitEncoding :=
    equal.comp (index.fanout firstIndex)
  exact (selectByBool Row).comp
    (chooseFirst.fanout (secondRow.fanout secondCase))

/-- The swap cell program exchanges the two selected rows. -/
@[simp] theorem denseSwapCellProgram_run
    (firstIndex secondIndex index : ℕ)
    (firstRow secondRow row : List ℕ × ℕ) :
    denseSwapCellProgram.run
        (((firstIndex, firstRow), (secondIndex, secondRow)),
          (index, row)) =
      if index = firstIndex then secondRow
      else if index = secondIndex then firstRow
      else row := by
  simp [denseSwapCellProgram]

/-- Two source-controlled lookups and one physical indexed scan. -/
noncomputable def denseSwapRowsProgram :
    Program ((ℕ × ℕ) × List (List ℕ × ℕ))
      (List (List ℕ × ℕ)) RowInput Rows := by
  let control : Program _ (ℕ × ℕ) RowInput Control :=
    projectFirst Control Rows
  let rows : Program _ (List (List ℕ × ℕ)) RowInput Rows :=
    projectSecond Control Rows
  let firstIndex : Program _ ℕ RowInput N :=
    (projectFirst N N).comp control
  let secondIndex : Program _ ℕ RowInput N :=
    (projectSecond N N).comp control
  let firstRow : Program _ (List ℕ × ℕ) RowInput Row :=
    (selectFramedListGetD Row ([], 0)).comp
      (firstIndex.fanout rows)
  let secondRow : Program _ (List ℕ × ℕ) RowInput Row :=
    (selectFramedListGetD Row ([], 0)).comp
      (secondIndex.fanout rows)
  let retained : Program _ ((ℕ × (List ℕ × ℕ)) ×
      (ℕ × (List ℕ × ℕ))) RowInput Retained :=
    (firstIndex.fanout firstRow).fanout
      (secondIndex.fanout secondRow)
  exact (indexedRetainedWordRow denseSwapCellProgram).comp
    (retained.fanout rows)

/-- The row swap program exchanges two rows. -/
@[simp] theorem denseSwapRowsProgram_run
    (first second : ℕ) (rows : List (List ℕ × ℕ)) :
    denseSwapRowsProgram.run ((first, second), rows) =
      rows.mapIdx fun index row =>
        if index = first then rows[second]?.getD ([], 0)
        else if index = second then rows[first]?.getD ([], 0)
        else row := by
  simp [denseSwapRowsProgram]

/-- The unary width is copied literally. -/
noncomputable def denseSwapSystemProgram :
    Program ((ℕ × ℕ) × DenseSystemWord)
      DenseSystemWord SystemInput DenseEncoding := by
  let control : Program _ (ℕ × ℕ) SystemInput Control :=
    projectFirst Control DenseEncoding
  let system : Program _ DenseSystemWord SystemInput
      DenseEncoding :=
    projectSecond Control DenseEncoding
  let count : Program _ ℕ SystemInput unaryNatBitEncoding :=
    (projectFirst unaryNatBitEncoding Rows).comp system
  let rows : Program _ (List (List ℕ × ℕ)) SystemInput Rows :=
    (projectSecond unaryNatBitEncoding Rows).comp system
  exact count.fanout
    (denseSwapRowsProgram.comp (control.fanout rows))

/-- The swap program exchanges two rows of a dense system. -/
@[simp] theorem denseSwapSystemProgram_run
    (first second : ℕ) (system : DenseSystemWord) :
    denseSwapSystemProgram.run ((first, second), system) =
      denseSwapSystem first second system := by
  simp [denseSwapSystemProgram, denseSwapSystem]

/-- Swapping rows keeps the number of rows. -/
@[simp] theorem denseSwapSystemProgram_rowCount
    (first second : ℕ) (system : DenseSystemWord) :
    (denseSwapSystemProgram.run
      ((first, second), system)).2.length = system.2.length := by
  simp [denseSwapSystem]

/-- For in-range row indices, the physical output is an exact row
permutation. -/
theorem denseSwapRowsProgram_perm
    (firstIndex secondIndex : ℕ)
    (rows : List (List ℕ × ℕ))
    (hfirst : firstIndex < rows.length)
    (hsecond : secondIndex < rows.length) :
    (denseSwapRowsProgram.run
        ((firstIndex, secondIndex), rows)).Perm rows := by
  let first : Fin rows.length := ⟨firstIndex, hfirst⟩
  let second : Fin rows.length := ⟨secondIndex, hsecond⟩
  let swap : Equiv.Perm (Fin rows.length) :=
    Equiv.swap first second
  have hprinted :
      denseSwapRowsProgram.run
          ((firstIndex, secondIndex), rows) =
        List.ofFn (fun index : Fin rows.length =>
          rows.get (swap index)) := by
    rw [denseSwapRowsProgram_run, List.mapIdx_eq_ofFn]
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
    swap.ofFn_comp_perm rows.get

/-- Swapping existing dense equations preserves their canonical
validity and complete solution set, even for equal indices. -/
theorem denseSwapSystemProgram_valid_and_solution_iff
    (modulus first second : ℕ)
    (system : DenseSystemWord) (labels : List ℕ)
    (hfirst : first < system.2.length)
    (hsecond : second < system.2.length) :
    (DenseSystemValid modulus
        (denseSwapSystemProgram.run ((first, second), system)) ↔
      DenseSystemValid modulus system) ∧
    (DenseSystemSolution modulus
        (denseSwapSystemProgram.run ((first, second), system)) labels ↔
      DenseSystemSolution modulus system labels) := by
  have hperm : (denseSwapSystem first second system).2.Perm
      system.2 := by
    simpa only [denseSwapSystem, denseSwapRowsProgram_run] using
      denseSwapRowsProgram_perm first second system.2
        hfirst hsecond
  rw [denseSwapSystemProgram_run]
  have hvalid : DenseSystemValid modulus
        (denseSwapSystem first second system) ↔
      DenseSystemValid modulus system := by
    simp only [DenseSystemValid, denseSwapSystem]
    constructor <;> rintro ⟨hp, hrows⟩
    · exact ⟨hp, fun row hrow =>
        hrows row (hperm.mem_iff.mpr hrow)⟩
    · exact ⟨hp, fun row hrow =>
        hrows row (hperm.mem_iff.mp hrow)⟩
  refine ⟨hvalid, ?_⟩
  unfold DenseSystemSolution
  rw [hvalid]
  simp only [denseSwapSystem]
  constructor <;> rintro ⟨hv, hl, hb, heq⟩
  · exact ⟨hv, hl, hb, fun row hrow =>
      heq row (hperm.mem_iff.mpr hrow)⟩
  · exact ⟨hv, hl, hb, fun row hrow =>
      heq row (hperm.mem_iff.mp hrow)⟩

/-- Swapping two in-range rows preserves validity of a dense system, and conversely. -/
theorem denseSwapSystemProgram_valid_iff
    (modulus first second : ℕ)
    (system : DenseSystemWord)
    (hfirst : first < system.2.length)
    (hsecond : second < system.2.length) :
    DenseSystemValid modulus
        (denseSwapSystemProgram.run ((first, second), system)) ↔
      DenseSystemValid modulus system :=
  (denseSwapSystemProgram_valid_and_solution_iff modulus
    first second system [] hfirst hsecond).1

/-- Swapping two rows does not change the solutions. -/
theorem denseSwapSystemProgram_solution_iff
    (modulus first second : ℕ)
    (system : DenseSystemWord) (labels : List ℕ)
    (hfirst : first < system.2.length)
    (hsecond : second < system.2.length) :
    DenseSystemSolution modulus
        (denseSwapSystemProgram.run ((first, second), system)) labels ↔
      DenseSystemSolution modulus system labels :=
  (denseSwapSystemProgram_valid_and_solution_iff modulus
    first second system labels hfirst hsecond).2

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
