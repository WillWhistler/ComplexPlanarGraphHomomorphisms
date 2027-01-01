module

public import SymPlGH.Bridge.Rational.RationalGaussianPhysicalSystemSource
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.RationalNormalization

/-!
# Paid readout of the last rational Gaussian coordinate

The source has coefficient rows, a right-hand side and one physical
unit marker per coordinate. The final marker denotes the distinguished
scalar. Ordered Gaussian elimination runs over all markers. The
program reads the last active row and divides its right-hand side by
its last coefficient. All indexing and rational arithmetic are paid
standard-TM2 programs, even for malformed input.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev Q_rationalGaussianUniqueLastCoordinateProgram := ratBitEncoding
abbrev QL_rationalGaussianUniqueLastCoordinateProgram := listBitEncoding Q_rationalGaussianUniqueLastCoordinateProgram
abbrev QLL_rationalGaussianUniqueLastCoordinateProgram := listBitEncoding QL_rationalGaussianUniqueLastCoordinateProgram
abbrev N_rationalGaussianUniqueLastCoordinateProgram := natBitEncoding
abbrev RationalGaussianUniqueLastCoordinateProgram.U := listBitEncoding unitBitEncoding
open RationalGaussianUniqueLastCoordinateProgram
abbrev RationalGaussianUniqueLastCoordinateProgram.System := prodBitEncoding QLL_rationalGaussianUniqueLastCoordinateProgram QL_rationalGaussianUniqueLastCoordinateProgram
abbrev Input_rationalGaussianUniqueLastCoordinateProgram := prodBitEncoding System U
private abbrev Gaussian := prodBitEncoding N_rationalGaussianUniqueLastCoordinateProgram QLL_rationalGaussianUniqueLastCoordinateProgram

/-- The physical row/rational selector for the last Gaussian pivot.
The readout is total: on inputs without a final pivot it returns the
default quotient zero. -/
noncomputable def rationalGaussianLastCoordinateProgram :
    Program ((List (List ℚ) × List ℚ) × List Unit)
      ℚ Input_rationalGaussianUniqueLastCoordinateProgram Q_rationalGaussianUniqueLastCoordinateProgram := by
  let gaussian :=
    (rationalMatrixGaussianSourceFold
      32768 4 rationalHistoryColumnCapConstant
      rationalHistoryColumnCapExponent).comp
      rationalGaussianPhysicalSystemSource
  let rank := (projectFirst N_rationalGaussianUniqueLastCoordinateProgram QLL_rationalGaussianUniqueLastCoordinateProgram).comp gaussian
  let rows := (projectSecond N_rationalGaussianUniqueLastCoordinateProgram QLL_rationalGaussianUniqueLastCoordinateProgram).comp gaussian
  let previous := subtractSucc.comp
    (rank.fanout (constant Input_rationalGaussianUniqueLastCoordinateProgram N_rationalGaussianUniqueLastCoordinateProgram 0))
  let selectedRow := (selectFramedListGetD QL_rationalGaussianUniqueLastCoordinateProgram []).comp
    (previous.fanout rows)
  let markers := projectSecond System U
  let count := (lengthFramedList unitBitEncoding).comp markers
  let last := subtractSucc.comp
    (count.fanout (constant Input_rationalGaussianUniqueLastCoordinateProgram N_rationalGaussianUniqueLastCoordinateProgram 0))
  let rhs := (selectFramedListGetD Q_rationalGaussianUniqueLastCoordinateProgram 0).comp
    (count.fanout selectedRow)
  let coefficient := (selectFramedListGetD Q_rationalGaussianUniqueLastCoordinateProgram 0).comp
    (last.fanout selectedRow)
  exact rationalDivision.comp (rhs.fanout coefficient)

/-- The last coordinate program reads the last coordinate of the unique solution. -/
@[simp] theorem rationalGaussianLastCoordinateProgram_run
    (coefficients : List (List ℚ))
    (rhs : List ℚ) (markers : List Unit) :
    let output :=
      (rationalMatrixGaussianSourceFold
        32768 4 rationalHistoryColumnCapConstant
        rationalHistoryColumnCapExponent).run
        (rationalGaussianPhysicalSystemSource.run
          ((coefficients, rhs), markers))
    let row := output.2[output.1 - 1]?.getD []
    rationalGaussianLastCoordinateProgram.run
        ((coefficients, rhs), markers) =
      (row[markers.length]?.getD 0) /
        (row[markers.length - 1]?.getD 0) := by
  simp [rationalGaussianLastCoordinateProgram]

/-- An echelon row supported only at the final column determines that
coordinate in every rational solution. -/
theorem rationalSystem_last_of_isolatingRow
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin (n + 1)) ℚ)
    (b : Fin m → ℚ)
    (row : Fin m)
    (hzero : ∀ j : Fin n, A row j.castSucc = 0)
    (hlast : A row (Fin.last n) ≠ 0)
    (x : Fin (n + 1) → ℚ)
    (hx : RationalSystem A b x) :
    x (Fin.last n) = b row / A row (Fin.last n) := by
  have hrow := hx row
  have hsum :
      A row (Fin.last n) * x (Fin.last n) = b row := by
    simpa [rationalRowDot, Fin.sum_univ_castSucc, hzero] using hrow
  exact (eq_div_iff hlast).2 (by simpa only [mul_comm] using hsum)

/-- The paid readout is the distinguished coordinate of every
original solution whenever the printed last active row isolates the
last coefficient. The premise is a concrete certificate on the
ordered Gaussian output, not an assumption about the program's value. -/
theorem rationalGaussianLastCoordinateProgram_exact_of_isolatingOutput
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin (n + 1)) ℚ)
    (b : Fin m → ℚ)
    (rank : ℕ)
    (result : RationalRowSystem (Fin m) (Fin (n + 1)))
    (hfold :
      (rationalMatrixGaussianSourceFold
        32768 4 rationalHistoryColumnCapConstant
        rationalHistoryColumnCapExponent).run
          ((0, List.ofFn fun row : Fin m =>
            List.ofFn (rationalAugmentedMatrix A b row)),
            List.range (n + 1)) =
        (rank, List.ofFn fun row : Fin m =>
          List.ofFn (rationalAugmentedMatrix
            result.matrix result.rhs row)))
    (row : Fin m) (hrow : row.val = rank - 1)
    (hzero : ∀ j : Fin n, result.matrix row j.castSucc = 0)
    (hlast : result.matrix row (Fin.last n) ≠ 0)
    (hsolutions : ∀ x : Fin (n + 1) → ℚ,
      RationalSystem result.matrix result.rhs x ↔
        RationalSystem A b x)
    (x : Fin (n + 1) → ℚ)
    (hx : RationalSystem A b x) :
    rationalGaussianLastCoordinateProgram.run
      ((List.ofFn (fun sourceRow : Fin m =>
          List.ofFn (A sourceRow)),
        List.ofFn b), List.replicate (n + 1) ()) =
      x (Fin.last n) := by
  rw [rationalGaussianLastCoordinateProgram_run,
    rationalGaussianPhysicalSystemSource_typed, hfold]
  simp only [List.length_replicate]
  have hrowWord :
      (List.ofFn fun sourceRow : Fin m =>
        List.ofFn (rationalAugmentedMatrix
          result.matrix result.rhs sourceRow))[rank - 1]?.getD [] =
        List.ofFn (rationalAugmentedMatrix
          result.matrix result.rhs row) := by
    simp [← hrow, row.isLt]
  rw [hrowWord]
  have hindex : n + 1 - 1 = n := by omega
  have hrhs :
      (List.ofFn (rationalAugmentedMatrix
        result.matrix result.rhs row))[n + 1]?.getD 0 =
        result.rhs row := by
    simp only [List.getElem?_ofFn]
    rw [dite_eq_left (by omega : n + 1 < n + 1 + 1)]
    simp only [Option.getD_some]
    convert rationalAugmentedMatrix_last
      result.matrix result.rhs row using 1
    congr 1
  have hcoefficient :
      (List.ofFn (rationalAugmentedMatrix
        result.matrix result.rhs row))[n]?.getD 0 =
        result.matrix row (Fin.last n) := by
    simp only [List.getElem?_ofFn]
    rw [dite_eq_left (by omega : n < n + 1 + 1)]
    simp only [Option.getD_some]
    convert rationalAugmentedMatrix_castSucc
      result.matrix result.rhs row (Fin.last n) using 1
    congr 1
  have hvalue := (rationalSystem_last_of_isolatingRow
    result.matrix result.rhs row hzero hlast x
    ((hsolutions x).mpr hx)).symm
  rw [hindex, hrhs, hcoefficient]
  exact hvalue

/-- If the last scheduled coefficient column creates a new pivot,
the paid quotient is the final coordinate of every solution. The
rank-increment premise is stated entirely in terms of two physical
Gaussian runs and can be checked independently of a chosen solution. -/
theorem rationalGaussianLastCoordinateProgram_exact_of_lastPivot
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin (n + 1)) ℚ)
    (b : Fin m → ℚ)
    (hpivot :
      ((rationalMatrixGaussianSourceFold
        32768 4 rationalHistoryColumnCapConstant
        rationalHistoryColumnCapExponent).run
          ((0, List.ofFn fun row : Fin m =>
            List.ofFn (rationalAugmentedMatrix A b row)),
            List.range (n + 1))).1 =
        ((rationalMatrixGaussianSourceFold
          32768 4 rationalHistoryColumnCapConstant
          rationalHistoryColumnCapExponent).run
            ((0, List.ofFn fun row : Fin m =>
              List.ofFn (rationalAugmentedMatrix A b row)),
              List.range n)).1 + 1)
    (x : Fin (n + 1) → ℚ)
    (hx : RationalSystem A b x) :
    rationalGaussianLastCoordinateProgram.run
      ((List.ofFn (fun sourceRow : Fin m =>
          List.ofFn (A sourceRow)),
        List.ofFn b), List.replicate (n + 1) ()) =
      x (Fin.last n) := by
  have hprefixColumns : ∀ column ∈ List.range n,
      column < n + 1 + 1 := by
    intro column hmem
    have := List.mem_range.mp hmem
    omega
  have hfullColumns : ∀ column ∈ List.range (n + 1),
      column < n + 1 + 1 := by
    intro column hmem
    have := List.mem_range.mp hmem
    omega
  have hphysicalPrefix :=
    rationalAugmentedGaussianSourceFold_exact
      A b (List.range n) hprefixColumns
  have hphysicalFull :=
    rationalAugmentedGaussianSourceFold_exact
      A b (List.range (n + 1)) hfullColumns
  rw [foldWords_eq_stateAfter] at hphysicalPrefix hphysicalFull
  obtain ⟨rank, middle, hprefix, hrank, _, _, hcleared,
    _, hsolutionPrefix⟩ :=
      rationalHistoryGaussianOrdered_prefix A b n (by omega)
  let column : Fin (n + 1) := Fin.last n
  obtain ⟨nextRank, result, hstep, hnextRank, _, _, _,
    hunit, hprior, _, hsolutionStep⟩ :=
      rationalHistoryPivotStep_ordered
        middle.matrix middle.rhs column hrank hcleared
  have hpartial :
      (rationalMatrixGaussianSourceFold
        32768 4 rationalHistoryColumnCapConstant
        rationalHistoryColumnCapExponent).run
          ((0, List.ofFn fun sourceRow : Fin m =>
            List.ofFn (rationalAugmentedMatrix A b sourceRow)),
            List.range n) =
        (rank, List.ofFn fun sourceRow : Fin m =>
          List.ofFn (rationalAugmentedMatrix
            middle.matrix middle.rhs sourceRow)) :=
    hphysicalPrefix.trans hprefix
  have hfull :
      (rationalMatrixGaussianSourceFold
        32768 4 rationalHistoryColumnCapConstant
        rationalHistoryColumnCapExponent).run
          ((0, List.ofFn fun sourceRow : Fin m =>
            List.ofFn (rationalAugmentedMatrix A b sourceRow)),
            List.range (n + 1)) =
        (nextRank, List.ofFn fun sourceRow : Fin m =>
          List.ofFn (rationalAugmentedMatrix
            result.matrix result.rhs sourceRow)) := by
    rw [hphysicalFull, List.range_succ,
      stateAfter_append_singleton, hprefix]
    exact hstep
  have hsuccess : nextRank = rank + 1 := by
    have hpivot' := hpivot
    rw [hfull, hpartial] at hpivot'
    exact hpivot'
  let row : Fin m := ⟨rank, by omega⟩
  have hrow : row.val = nextRank - 1 := by
    simp [row, hsuccess]
  have hzero : ∀ j : Fin n,
      result.matrix row j.castSucc = 0 := by
    intro j
    exact hprior row rfl hsuccess j.castSucc (by
      dsimp [column]
      simp)
  have hlast : result.matrix row (Fin.last n) ≠ 0 := by
    rw [hunit row rfl hsuccess]
    norm_num
  exact rationalGaussianLastCoordinateProgram_exact_of_isolatingOutput
    A b nextRank result hfull row hrow hzero hlast
    (fun y => (hsolutionStep y).trans (hsolutionPrefix y))
    x hx

end SymPlGH.Bridge
