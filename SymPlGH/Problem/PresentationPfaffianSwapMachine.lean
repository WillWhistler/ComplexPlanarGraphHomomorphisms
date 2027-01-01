module

public import SymPlGH.Problem.PresentationPfaffianPivotSearchMachine
public import SymPlGH.Complexity.Structured.FramedListSet
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Algorithm.Pfaffian.GeneralRowAddition

/-!
# Certified pivot row and column swaps

The finite Pfaffian recurrence moves a nonzero entry of row zero into
column one by swapping vertex labels. This module performs that same
simultaneous row/column swap on a physically framed matrix. The generic
list swap is total even on malformed or out-of-range inputs; the exact
matrix-relabelling bridge applies on square rows with an in-range pivot.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Algorithm.Pfaffian

abbrev PresentationPfaffianSwapMachine.N := natBitEncoding
open PresentationPfaffianSwapMachine
abbrev PresentationPfaffianSwapMachine.pairN := prodBitEncoding N N

/-- Total two-position list swap. Missing entries use the supplied
default; an out-of-range `List.set` is an identity. -/
def numericSwapList {α : Type} (default : α)
    (values : List α) (first second : ℕ) : List α :=
  (values.set first (values[second]?.getD default)).set
    second (values[first]?.getD default)

/-- Standard TM2 implementation of a two-position framed-list swap. -/
noncomputable def numericSwapFramedListProgram
    {α : Type} (encoding : BitEncoding α) (default : α) :
    Program (List α × (ℕ × ℕ)) (List α)
      (prodBitEncoding (listBitEncoding encoding) pairN)
      (listBitEncoding encoding) := by
  let listEncoding := listBitEncoding encoding
  let inputEncoding := prodBitEncoding listEncoding pairN
  let values : Program _ _ inputEncoding listEncoding :=
    projectFirst listEncoding pairN
  let indices : Program _ _ inputEncoding pairN :=
    projectSecond listEncoding pairN
  let first : Program _ _ inputEncoding N :=
    (projectFirst N N).comp indices
  let second : Program _ _ inputEncoding N :=
    (projectSecond N N).comp indices
  let firstValue :=
    (selectFramedListGetD encoding default).comp
      (first.fanout values)
  let secondValue :=
    (selectFramedListGetD encoding default).comp
      (second.fanout values)
  let firstSet :=
    (setFramedList encoding).comp
      ((first.fanout secondValue).fanout values)
  exact ((setFramedList encoding).comp
    ((second.fanout firstValue).fanout firstSet)).transport
      (fun input => numericSwapList default
        input.1 input.2.1 input.2.2)
      (by
        rintro ⟨xs, i, j⟩
        simp [numericSwapList, firstSet, firstValue,
          secondValue, first, second, values, indices])

/-- Running `numericSwapFramedListProgram` on `(values, (first, second))` returns `numericSwapList
    default values first second`. -/
@[simp] theorem numericSwapFramedListProgram_run
    {α : Type} (encoding : BitEncoding α) (default : α)
    (values : List α) (first second : ℕ) :
    (numericSwapFramedListProgram encoding default).run
        (values, (first, second)) =
      numericSwapList default values first second :=
  rfl

/-- With both indices present, the total list update is the ordinary
finite-index transposition on every entry. -/
theorem numericSwapList_getElem
    {α : Type} (default : α)
    (values : List α) (first second index : ℕ)
    (hfirst : first < values.length)
    (hsecond : second < values.length)
    (hindex : index < values.length) :
    (numericSwapList default values first second)[index]'(by
      simpa [numericSwapList] using hindex) =
      values[((Equiv.swap
        (⟨first, hfirst⟩ : Fin values.length)
        ⟨second, hsecond⟩)
        ⟨index, hindex⟩).val] := by
  simp [numericSwapList, Equiv.swap_apply_def,
    List.getElem_set, hfirst, hsecond]
  by_cases hi : index = first <;>
    by_cases hj : index = second <;>
    simp_all [eq_comm]

/-- Swapping two entries of the list of a tuple gives the list of the swapped tuple. -/
theorem numericSwapList_ofFn
    {α : Type} {n : ℕ} (default : α)
    (values : Fin n → α) (first second : Fin n) :
    numericSwapList default (List.ofFn values)
        first.val second.val =
      List.ofFn (fun index =>
        values ((Equiv.swap first second) index)) := by
  apply List.ext_getElem
  · simp [numericSwapList]
  · intro index hleft hright
    have hindex : index < n := by
      simpa using hright
    have hswap := numericSwapList_getElem default
      (List.ofFn values) first.val second.val index
      (by simp)
      (by simp)
      (by simpa using hindex)
    simp only [List.getElem_ofFn] at hswap ⊢
    rw [hswap]
    congr 1
    apply Fin.ext
    simp [Equiv.swap_apply_def, Fin.ext_iff]
    split_ifs <;> rfl

/-- Move pivot column `pivot` to column one and perform the same swap on
rows. The full matrix remains a nested physical list. -/
def presentationNumericSwapMatrix
    {d : ℕ} (P : Presentation d)
    (matrix : List (List P.K)) (pivot : ℕ) :
    List (List P.K) :=
  (numericSwapList [] matrix 1 pivot).map
    (fun row => numericSwapList (0 : P.K) row 1 pivot)

/-- Standard TM2 simultaneous row/column pivot relabelling. -/
noncomputable def presentationNumericSwapMatrixProgram
    {d : ℕ} (P : Presentation d) :
    Program (List (List P.K) × ℕ) (List (List P.K))
      (prodBitEncoding
        (presentationNumericMatrixEncoding P) N)
      (presentationNumericMatrixEncoding P) := by
  let rowEncoding := listBitEncoding P.bitEncoding
  let matrixEncoding := presentationNumericMatrixEncoding P
  let inputEncoding := prodBitEncoding matrixEncoding N
  let matrix : Program _ _ inputEncoding matrixEncoding :=
    projectFirst matrixEncoding N
  let pivot : Program _ _ inputEncoding N :=
    projectSecond matrixEncoding N
  let one : Program _ _ inputEncoding N :=
    constant inputEncoding N 1
  let swappedRows :=
    (numericSwapFramedListProgram rowEncoding []).comp
      (matrix.fanout (one.fanout pivot))
  let clientInputEncoding := prodBitEncoding N rowEncoding
  let clientPivot : Program _ _ clientInputEncoding N :=
    projectFirst N rowEncoding
  let clientRow : Program _ _ clientInputEncoding rowEncoding :=
    projectSecond N rowEncoding
  let clientOne : Program _ _ clientInputEncoding N :=
    constant clientInputEncoding N 1
  let swapColumns :=
    (numericSwapFramedListProgram P.bitEncoding 0).comp
      (clientRow.fanout
        (clientOne.fanout clientPivot))
  exact ((retainedWordRow swapColumns).comp
    (pivot.fanout swappedRows)).transport
      (fun input => presentationNumericSwapMatrix P
        input.1 input.2)
      (by
        rintro ⟨M, p⟩
        simp [presentationNumericSwapMatrix, swapColumns,
          swappedRows, clientPivot, clientRow,
          clientOne, one, matrix, pivot])

/-- Running `presentationNumericSwapMatrixProgram` on `(matrix, pivot)` returns
    `presentationNumericSwapMatrix P matrix pivot`. -/
@[simp] theorem presentationNumericSwapMatrixProgram_run
    {d : ℕ} (P : Presentation d)
    (matrix : List (List P.K)) (pivot : ℕ) :
    (presentationNumericSwapMatrixProgram P).run
        (matrix, pivot) =
      presentationNumericSwapMatrix P matrix pivot :=
  rfl

/-- On a square matrix, the physical row and column list swaps print the
same ordered matrix as the canonical algebraic relabelling. -/
theorem presentationNumericSwapMatrix_eq_relabel
    {d : ℕ} (P : Presentation d) {m : ℕ}
    (matrix : Matrix (Fin (2 * (m + 1)))
      (Fin (2 * (m + 1))) P.K)
    (pivot : Fin (2 * (m + 1))) :
    presentationNumericSwapMatrix P
        (presentationMatrixRows matrix) pivot.val =
      presentationMatrixRows
        (relabel matrix (Equiv.swap 1 pivot)) := by
  let one : Fin (2 * (m + 1)) := ⟨1, by omega⟩
  have hone : one = (1 : Fin (2 * (m + 1))) := by
    apply Fin.ext
    have hn : 1 < 2 * (m + 1) := by omega
    simp [one, Nat.mod_eq_of_lt hn]
  change
    (numericSwapList []
      (List.ofFn fun row : Fin (2 * (m + 1)) =>
        List.ofFn fun column : Fin (2 * (m + 1)) =>
          matrix row column) one.val pivot.val).map
        (fun row => numericSwapList (0 : P.K)
          row one.val pivot.val) =
      List.ofFn (fun row : Fin (2 * (m + 1)) =>
        List.ofFn (fun column : Fin (2 * (m + 1)) =>
          matrix ((Equiv.swap 1 pivot) row)
            ((Equiv.swap 1 pivot) column)))
  rw [numericSwapList_ofFn []
    (fun row : Fin (2 * (m + 1)) =>
      List.ofFn fun column : Fin (2 * (m + 1)) =>
        matrix row column) one pivot]
  simp only [List.map_ofFn]
  apply congrArg List.ofFn
  funext row
  simp only [Function.comp_apply]
  rw [numericSwapList_ofFn (0 : P.K)
    (fun column : Fin (2 * (m + 1)) =>
      matrix ((Equiv.swap one pivot) row) column)
    one pivot]
  rw [hone]

end SymPlGH.Problem
