module

public import SymPlGH.Problem.GraphMatrixPinned.GraphMatrixPinnedCoefficientOutputSize
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery

/-!
# Fixed-point substitution from a pinned coefficient row

For a fixed integer polynomial matrix, one query for the canonical signed
coefficient row recovers the pinned matrix value at a fixed integer point.
The query is the original pinned source, with its entire code copied.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

variable {k l : ℕ}

/-- Source value obtained by specializing a fixed polynomial matrix. -/
noncomputable def pinnedPolynomialSpecializedValue
    (M : Fin k → Fin l → Polynomial ℤ)
    (diagonalRelation : Fin k × Fin l → Prop)
    (point : ℤ) (source : PinnedTwoEquivCode k l) : ℤ :=
  pinnedTwoEquivCodeValue
    (fun i j => Polynomial.eval point (M i j))
    source diagonalRelation

/-- The canonical coefficient-row oracle for a fixed polynomial matrix. -/
noncomputable def pinnedPolynomialCoefficientValue
    (M : Fin k → Fin l → Polynomial ℤ)
    (diagonalRelation : Fin k × Fin l → Prop)
    (source : PinnedTwoEquivCode k l) : List ℤ :=
  pinnedTwoEquivCodeCoefficientRow M
    (pinnedPolynomialMatrixDegree M) source diagonalRelation

/-- One identity query followed by the checked fixed-point Horner program. -/
noncomputable def pinnedPolynomialProgramRecovery
    (M : Fin k → Fin l → Polynomial ℤ)
    (diagonalRelation : Fin k × Fin l → Prop)
    (point : ℤ) :
    ProgramRecovery
      (pinnedTwoEquivCodeBitEncoding k l)
      (pinnedTwoEquivCodeBitEncoding k l)
      intBitEncoding (listBitEncoding intBitEncoding)
      (pinnedPolynomialSpecializedValue M diagonalRelation point)
      (pinnedPolynomialCoefficientValue M diagonalRelation) where
  transformProgram :=
    Program.identity (pinnedTwoEquivCodeBitEncoding k l)
  recoverProgram :=
    (fixedIntegerPolynomialEvalProgram point).comp
      (projectSecond (pinnedTwoEquivCodeBitEncoding k l)
        (listBitEncoding intBitEncoding))
  correct source := by
    exact fixedIntegerPolynomialEvalProgram_pinnedCode
      M (pinnedPolynomialMatrixDegree M)
      (pinnedPolynomialMatrixDegree_entry_le M)
      source diagonalRelation point

/-- A structured one-query reduction from the specialized value to
the canonical signed coefficient row on the identical pinned source. -/
noncomputable def pinnedPolynomialStructuredFiniteQuery
    (M : Fin k → Fin l → Polynomial ℤ)
    (diagonalRelation : Fin k × Fin l → Prop)
    (point : ℤ) :
    StructuredFiniteQuery
      (pinnedTwoEquivCodeBitEncoding k l)
      (pinnedTwoEquivCodeBitEncoding k l)
      intBitEncoding (listBitEncoding intBitEncoding)
      (pinnedPolynomialSpecializedValue M diagonalRelation point)
      (pinnedPolynomialCoefficientValue M diagonalRelation) :=
  (pinnedPolynomialProgramRecovery M diagonalRelation point).toStructuredFiniteQuery []

/-- The finite query on `source` asks the single query `source`. -/
@[simp] theorem pinnedPolynomialStructuredFiniteQuery_queries
    (M : Fin k → Fin l → Polynomial ℤ)
    (diagonalRelation : Fin k × Fin l → Prop)
    (point : ℤ) (source : PinnedTwoEquivCode k l) :
    (pinnedPolynomialStructuredFiniteQuery M diagonalRelation point).queries source =
      [source] := rfl

/-- A polynomial realizing the fixed-matrix coefficient response bound. -/
noncomputable def pinnedPolynomialResponsePolynomial
    (M : Fin k → Fin l → Polynomial ℤ) : Polynomial ℕ :=
  let degree := pinnedPolynomialMatrixDegree M
  let height := pinnedPolynomialMatrixHeight M
  Polynomial.C 2 + Polynomial.C 2 *
    (Polynomial.X * Polynomial.C degree + 1) *
      (Polynomial.X *
        (Polynomial.C (k * l + 1) *
          (Polynomial.X * Polynomial.C degree + 2) *
          Polynomial.C (height + 1)) + 3)

/-- The response polynomial evaluated at the source size is the coefficient response bound. -/
@[simp] theorem pinnedPolynomialResponsePolynomial_eval
    (M : Fin k → Fin l → Polynomial ℤ) (sourceSize : ℕ) :
    (pinnedPolynomialResponsePolynomial M).eval sourceSize =
      pinnedCoefficientResponseBound k l
        (pinnedPolynomialMatrixDegree M)
        (pinnedPolynomialMatrixHeight M) sourceSize := by
  simp [pinnedPolynomialResponsePolynomial,
    pinnedCoefficientResponseBound]

end SymPlGH.Problem.GraphMatrix
