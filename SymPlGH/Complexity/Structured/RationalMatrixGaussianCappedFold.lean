module

public import SymPlGH.Complexity.Structured.RationalMatrixPivotColumnStepProgram
public import SymPlGH.Complexity.Structured.CappedThreadFold

/-!
# Capped physical rational Gaussian column fold

A framed column-index list drives the rank-carrying pivot machine.
The unary cap protects every complete matrix state; if every
ordinary prefix fits, the standard-TM2 fold returns exactly the
uncapped Gaussian state. A source-relative bound across all columns
is a separate mathematical input to an uncapped solver.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Complexity.TM2ThreadedListFold

abbrev RationalMatrixGaussianCappedFold.QL := listBitEncoding ratBitEncoding
open RationalMatrixGaussianCappedFold
abbrev RationalMatrixGaussianCappedFold.QLL := listBitEncoding QL
abbrev RationalMatrixGaussianCappedFold.N := natBitEncoding
abbrev RationalMatrixGaussianCappedFold.State := prodBitEncoding N QLL

/-- The capped fold of Gaussian elimination steps over the columns of a rational matrix. -/
noncomputable def rationalMatrixGaussianCappedFold
    (constant exponent : ℕ) :
    Program
      ((ℕ × (ℕ × List (List ℚ))) × List ℕ)
      (ℕ × (ℕ × List (List ℚ)))
      (inputEncoding
        (cappedThreadStateEncoding State) N)
      (cappedThreadStateEncoding State) :=
  cappedThreadFold State N
    (rationalMatrixPivotColumnStepProgram constant exponent)
      (0, [])

/-- If every prefix state fits under the cap, the capped Gaussian fold equals the ordinary fold of
    column steps. -/
theorem rationalMatrixGaussianCappedFold_exact
    (constant exponent cap : ℕ)
    (initial : ℕ × List (List ℚ))
    (columns : List ℕ)
    (hprefix : ∀ consumed remaining,
      columns = consumed ++ remaining →
      State.size
        (stateAfter
          (rationalMatrixPivotColumnStepProgram
            constant exponent).run initial consumed) ≤ cap) :
    (rationalMatrixGaussianCappedFold constant exponent).run
      ((cap, initial), columns) =
    (cap,
      foldWords
        (rationalMatrixPivotColumnStepProgram
          constant exponent).run (initial, columns)) :=
  cappedThreadFold_run_of_prefixBound State N
    (rationalMatrixPivotColumnStepProgram constant exponent)
      (0, []) initial cap columns hprefix

end SymPlGH.Complexity.Structured
