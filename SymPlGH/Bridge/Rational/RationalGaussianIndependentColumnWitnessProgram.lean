module

public import SymPlGH.Bridge.Rational.RationalGaussianPhysicalSystemSource
public import SymPlGH.Complexity.Structured.RationalTwoPassInverseProgram
public import SymPlGH.Complexity.Structured.RationalMatrixVectorProgram
public import SymPlGH.Complexity.Structured.FramedListSplitAt

/-!
# Physical Gaussian witness on independent columns

The complete source supplies rational equality rows, a right-hand
side, and one marker per variable. Gaussian elimination prints an
aligned echelon system. The marker count selects its first square
coefficient block and corresponding right-hand side. A source-paid
two-pass inverse and matrix-vector product print a candidate
solution. Finite correctness under full column rank and feasibility
is established separately.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev Q_rationalGaussianIndependentColumnWitnessProgram := ratBitEncoding
abbrev QL_rationalGaussianIndependentColumnWitnessProgram := listBitEncoding Q_rationalGaussianIndependentColumnWitnessProgram
abbrev QLL_rationalGaussianIndependentColumnWitnessProgram := listBitEncoding QL_rationalGaussianIndependentColumnWitnessProgram
abbrev UL_rationalGaussianIndependentColumnWitnessProgram := listBitEncoding unitBitEncoding
abbrev N_rationalGaussianIndependentColumnWitnessProgram := natBitEncoding
abbrev RationalGaussianIndependentColumnWitnessProgram.System := prodBitEncoding QLL_rationalGaussianIndependentColumnWitnessProgram QL_rationalGaussianIndependentColumnWitnessProgram
open RationalGaussianIndependentColumnWitnessProgram
abbrev RationalGaussianIndependentColumnWitnessProgram.Raw := prodBitEncoding System UL_rationalGaussianIndependentColumnWitnessProgram

/-- Print the candidate solution from the source-paid Gaussian
echelon output and its invertible leading square block. -/
noncomputable def rationalGaussianIndependentColumnWitnessProgram :
    Program ((List (List ℚ) × List ℚ) × List Unit)
      (List ℚ) Raw QL_rationalGaussianIndependentColumnWitnessProgram := by
  let source := rationalGaussianPhysicalSystemSource
  let gaussian :=
    (rationalMatrixGaussianSourceFold
      32768 4 rationalHistoryColumnCapConstant
      rationalHistoryColumnCapExponent).comp source
  let rows := (projectSecond N_rationalGaussianIndependentColumnWitnessProgram QLL_rationalGaussianIndependentColumnWitnessProgram).comp gaussian
  let markers := projectSecond System UL_rationalGaussianIndependentColumnWitnessProgram
  let count := (lengthFramedList unitBitEncoding).comp markers
  let first := (takeFramedList QL_rationalGaussianIndependentColumnWitnessProgram).comp (count.fanout rows)
  let square := (retainedWordRow (takeFramedList Q_rationalGaussianIndependentColumnWitnessProgram)).comp
    (count.fanout first)
  let right := rationalColumnProgram.comp (first.fanout count)
  let inverse :=
    (rationalTwoPassInverseProgram
      rationalHistoryColumnCapConstant
      rationalHistoryColumnCapExponent).comp square
  exact rationalMatrixVectorProgram.comp (inverse.fanout right)

/-- The physical run performs Gaussian elimination, selects the
leading square coefficient block, inverts it, and applies it to the
selected right-hand side. -/
theorem rationalGaussianIndependentColumnWitnessProgram_run
    (rows : List (List ℚ)) (rhs : List ℚ)
    (markers : List Unit) :
    let output :=
      (rationalMatrixGaussianSourceFold
        32768 4 rationalHistoryColumnCapConstant
        rationalHistoryColumnCapExponent).run
          (rationalGaussianPhysicalSystemSource.run
            ((rows, rhs), markers))
    let first := output.2.take markers.length
    let square := first.map fun row =>
      row.take markers.length
    let right := first.map fun row =>
      row[markers.length]?.getD 0
    rationalGaussianIndependentColumnWitnessProgram.run
        ((rows, rhs), markers) =
      rationalMatrixVectorProgram.run
        ((rationalTwoPassInverseProgram
          rationalHistoryColumnCapConstant
          rationalHistoryColumnCapExponent).run square,
          right) := by
  simp [rationalGaussianIndependentColumnWitnessProgram,
    rationalColumnProgram_run]

end SymPlGH.Bridge
