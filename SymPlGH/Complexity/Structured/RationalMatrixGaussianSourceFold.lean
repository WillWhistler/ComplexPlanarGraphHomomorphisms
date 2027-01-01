module

public import SymPlGH.Complexity.Structured.RationalMatrixGaussianCappedFold
public import SymPlGH.Complexity.Structured.PhysicalMonomialBudget

/-!
# Source-paid rational Gaussian column fold

The complete matrix, initial rank and column list print one unary
monomial cap before the physical fold starts. The machine has a
polynomial-time implementation for every physical source. Exactness
uses the explicit mathematical bound that all ordinary Gaussian
prefix states fit the printed cap.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Complexity.TM2ThreadedListFold

abbrev RationalMatrixGaussianSourceFold.QL := listBitEncoding ratBitEncoding
open RationalMatrixGaussianSourceFold
abbrev RationalMatrixGaussianSourceFold.QLL := listBitEncoding QL
abbrev RationalMatrixGaussianSourceFold.N := natBitEncoding
abbrev RationalMatrixGaussianSourceFold.State := prodBitEncoding N QLL
abbrev RationalMatrixGaussianSourceFold.Source := inputEncoding State N

/-- The source-paid fold of Gaussian elimination steps over the columns of a rational matrix. -/
noncomputable def rationalMatrixGaussianSourceFold
    (capConstant capExponent stepConstant stepExponent : ℕ) :
    Program
      ((ℕ × List (List ℚ)) × List ℕ)
      (ℕ × List (List ℚ))
      Source State := by
  let initial := projectFirst State (listBitEncoding N)
  let columns := projectSecond State (listBitEncoding N)
  let cap := physicalMonomialBudget Source capConstant capExponent
  let input := (cap.fanout initial).fanout columns
  exact (projectSecond unaryNatBitEncoding State).comp
    ((rationalMatrixGaussianCappedFold
      stepConstant stepExponent).comp input)

/-- The source-paid Gaussian fold runs the capped fold with the cap printed from the input size. -/
theorem rationalMatrixGaussianSourceFold_run
    (capConstant capExponent stepConstant stepExponent : ℕ)
    (initial : ℕ × List (List ℚ))
    (columns : List ℕ) :
    (rationalMatrixGaussianSourceFold
      capConstant capExponent stepConstant stepExponent).run
        (initial, columns) =
      ((rationalMatrixGaussianCappedFold
        stepConstant stepExponent).run
          ((capConstant *
              (Source.size (initial, columns) + 1) ^
                capExponent, initial), columns)).2 := by
  change ((rationalMatrixGaussianCappedFold
    stepConstant stepExponent).run
      (((physicalMonomialBudget Source capConstant
        capExponent).run (initial, columns), initial),
        columns)).2 = _
  rw [physicalMonomialBudget_run]

/-- If every prefix state fits under the source-printed cap, the source-paid Gaussian fold equals
    the ordinary fold of column steps. -/
theorem rationalMatrixGaussianSourceFold_exact
    (capConstant capExponent stepConstant stepExponent : ℕ)
    (initial : ℕ × List (List ℚ))
    (columns : List ℕ)
    (hprefix : ∀ consumed remaining,
      columns = consumed ++ remaining →
      State.size
        (stateAfter
          (rationalMatrixPivotColumnStepProgram
            stepConstant stepExponent).run
          initial consumed) ≤
        capConstant *
          (Source.size (initial, columns) + 1) ^
            capExponent) :
    (rationalMatrixGaussianSourceFold
      capConstant capExponent stepConstant stepExponent).run
        (initial, columns) =
      foldWords
        (rationalMatrixPivotColumnStepProgram
          stepConstant stepExponent).run
        (initial, columns) := by
  rw [rationalMatrixGaussianSourceFold_run]
  rw [rationalMatrixGaussianCappedFold_exact
    stepConstant stepExponent
      (capConstant *
        (Source.size (initial, columns) + 1) ^
          capExponent)
      initial columns hprefix]

end SymPlGH.Complexity.Structured
