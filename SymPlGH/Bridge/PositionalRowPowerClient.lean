module

public import SymPlGH.Bridge.BoundedPositionalConvolutionBridge
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.NaturalListSum
public import SymPlGH.Complexity.Structured.UnaryConversion

/-!
# Exact row-power coefficients on positional exponent rows

The earlier bounded row coefficient machine caps every exponent by the
unary degree. A convolution term can exceed its individual factor
degree, even though it remains below the total product degree. This
module supplies the required validity guard and a value theorem for
fixed-length positional rows.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Statement

variable {X : Type} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
/-- The sum of a fixed-length positional row is the total degree of
its corresponding finitely supported exponent. -/
theorem positionalExponentFinsupp_sum
    (row : List ℕ) (hlength : row.length = Fintype.card X) :
    (positionalExponentFinsupp (C := X) row).sum
      (fun _ value => value) = row.sum := by
  let s := positionalExponentFinsupp (C := X) row
  have hequiv :
      (∑ x : X, s x) =
        ∑ i : Fin (Fintype.card X),
          s ((Fintype.equivFin X).symm i) := by
    exact (Equiv.sum_comp (Fintype.equivFin X).symm
      (fun x : X => s x)).symm
  calc
    s.sum (fun _ value => value) = ∑ x : X, s x := by
      rw [Finsupp.sum_fintype _ _ (by simp)]
    _ = ∑ i : Fin (Fintype.card X),
          s ((Fintype.equivFin X).symm i) := hequiv
    _ = (finsuppExponentRow s).sum := by
      simp [finsuppExponentRow, List.sum_ofFn]
    _ = row.sum := by
      rw [finsuppExponentRow_positionalExponentFinsupp
        row hlength]

/-- A fixed-length positional row of total degree at most the unary
bound is a canonical bounded monomial exponent. -/
theorem positionalRow_boundedExponent
    (power : ℕ) (row : List ℕ)
    (hlength : row.length = Fintype.card X)
    (hsum : row.sum ≤ power) :
    ∃ target : BoundedMonomialExponent X power,
      boundedExponentBinaryCoordinates power target = row ∧
        boundedExponentFinsupp X power target =
          positionalExponentFinsupp (C := X) row := by
  obtain ⟨target, htarget⟩ :=
    boundedExponentFinsupp_surjective_of_sum_le X power
      (positionalExponentFinsupp (C := X) row)
      (by simpa [positionalExponentFinsupp_sum row hlength]
        using hsum)
  refine ⟨target, ?_, htarget⟩
  rw [boundedExponentBinaryCoordinates_eq_finsuppRow,
    htarget,
    finsuppExponentRow_positionalExponentFinsupp row hlength]

/-- Exact value of the binary row machine whenever the
positional row's total degree is within the source-paid factor
degree. -/
theorem boundedMatrixRowPowerBinaryProgram_run_of_sum_le
    {d : ℕ} (P : Presentation d)
    (G : Matrix X X P.K) (matrixRow : X)
    (power : ℕ) (row : List ℕ)
    (hlength : row.length = Fintype.card X)
    (hsum : row.sum ≤ power) :
    (boundedMatrixRowPowerBinaryProgram P G matrixRow).run
      (row, power) =
    directLinearPowerCoefficient (fun x => G matrixRow x)
      power (positionalExponentFinsupp (C := X) row) := by
  obtain ⟨target, hrow, htarget⟩ :=
    positionalRow_boundedExponent power row hlength hsum
  subst row
  rw [boundedMatrixRowPowerBinaryProgram_run,
    directMatrixRowPowerTable_eq_coeff,
    coeff_linearForm_pow_eq_direct,
    htarget]

/-- A costed fixed-row client that checks the *uncapped* positional
total before invoking the source-paid binary coefficient machine.
Any row with total degree different from the supplied unary factor
degree receives zero. -/
noncomputable def exactPositionalMatrixRowPowerProgram
    {d : ℕ} (P : Presentation d)
    (G : Matrix X X P.K) (matrixRow : X) :
    Program (List ℕ × ℕ) P.K
      (prodBitEncoding (listBitEncoding natBitEncoding)
        unaryNatBitEncoding) P.bitEncoding := by
  let N := listBitEncoding natBitEncoding
  let U := unaryNatBitEncoding
  let I := prodBitEncoding N U
  let counts := projectFirst N U
  let degree := projectSecond N U
  let rowSum := naturalListSum.comp counts
  let degreeBinary := unaryToBinary.comp degree
  let valid := equal.comp (rowSum.fanout degreeBinary)
  let coefficient := boundedMatrixRowPowerBinaryProgram
    P G matrixRow
  let zero := constant I P.bitEncoding (0 : P.K)
  exact (selectByBool P.bitEncoding).comp
    (valid.fanout (coefficient.fanout zero))

/-- The row power program computes the row power when the row sums to the power and zero otherwise. -/
@[simp] theorem exactPositionalMatrixRowPowerProgram_run
    {d : ℕ} (P : Presentation d)
    (G : Matrix X X P.K) (matrixRow : X)
    (row : List ℕ) (power : ℕ) :
    (exactPositionalMatrixRowPowerProgram P G matrixRow).run
      (row, power) =
      if row.sum = power then
        (boundedMatrixRowPowerBinaryProgram P G matrixRow).run
          (row, power)
      else 0 := by
  simp [exactPositionalMatrixRowPowerProgram]

/-- On every row of the fixed coordinate length, the guarded costed
machine computes the corresponding exact linear-power coefficient.
The factor degree is paid for by its unary source encoding. -/
theorem exactPositionalMatrixRowPowerProgram_run_eq_direct
    {d : ℕ} (P : Presentation d)
    (G : Matrix X X P.K) (matrixRow : X)
    (row : List ℕ) (power : ℕ)
    (hlength : row.length = Fintype.card X) :
    (exactPositionalMatrixRowPowerProgram P G matrixRow).run
      (row, power) =
      directLinearPowerCoefficient (fun x => G matrixRow x)
        power (positionalExponentFinsupp (C := X) row) := by
  rw [exactPositionalMatrixRowPowerProgram_run]
  by_cases hsum : row.sum = power
  · rw [ite_eq_left hsum]
    exact boundedMatrixRowPowerBinaryProgram_run_of_sum_le
      P G matrixRow power row hlength (by omega)
  · rw [ite_eq_right hsum]
    simp [directLinearPowerCoefficient,
      positionalExponentFinsupp_sum row hlength, hsum]

end SymPlGH.Bridge
