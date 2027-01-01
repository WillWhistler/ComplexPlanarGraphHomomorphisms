module

public import SymPlGH.Problem.GraphMatrixPinned.GraphMatrixPinnedEncodedValue
public import SymPlGH.Problem.TutteDiagonalShiftStepCorrect
public import SymPlGH.Complexity.Structured.FixedIntegerPolynomialEval

/-!
# Degree bound for pinned matrix sums

Unary pins and diagonal marks remove assignment terms; they do not
increase the degree contributed by the fixed polynomial matrix.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical BigOperators

variable {k l : ℕ}

/-- If every matrix entry has degree at most `bound`, the pinned
polynomial value has degree at most the number of variables times
`bound`, regardless of repeated or conflicting unary constraints. -/
theorem twoEquivPinnedValue_natDegree_le
    (M : Fin k → Fin l → Polynomial ℤ)
    (bound : ℕ)
    (hbound : ∀ i j, (M i j).natDegree ≤ bound)
    (input : TwoEquivCode)
    (pins : List (Fin input.val.1.val.variableCount ×
      (Fin k × Fin l)))
    (diagonal : List (Fin input.val.1.val.variableCount))
    (diagonalRelation : Fin k × Fin l → Prop) :
    (twoEquivPinnedValue M input pins diagonal
      diagonalRelation).natDegree ≤
      input.val.1.val.variableCount * bound := by
  classical
  unfold twoEquivPinnedValue
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro assignment _
  by_cases hc : TwoEquivPinnedCompatible input pins diagonal
      diagonalRelation assignment
  · simp only [ite_eq_left hc]
    calc
      (∏ vertex : Fin input.val.1.val.variableCount,
          M (assignment vertex).1 (assignment vertex).2).natDegree ≤
        ∑ vertex : Fin input.val.1.val.variableCount,
          (M (assignment vertex).1
            (assignment vertex).2).natDegree := by
              simpa using Polynomial.natDegree_prod_le
                (s := Finset.univ)
                (f := fun vertex : Fin input.val.1.val.variableCount =>
                  M (assignment vertex).1 (assignment vertex).2)
      _ ≤ ∑ _vertex : Fin input.val.1.val.variableCount,
          bound := by
            apply Finset.sum_le_sum
            intro vertex _
            exact hbound _ _
      _ = input.val.1.val.variableCount * bound := by simp
  · simp [hc]

/-- The same source-paid degree bound for the physically encoded
pinned instance. -/
theorem pinnedTwoEquivCodeValue_natDegree_le
    (M : Fin k → Fin l → Polynomial ℤ)
    (bound : ℕ)
    (hbound : ∀ i j, (M i j).natDegree ≤ bound)
    (source : PinnedTwoEquivCode k l)
    (diagonalRelation : Fin k × Fin l → Prop) :
    (pinnedTwoEquivCodeValue M source
      diagonalRelation).natDegree ≤
      source.val.1.val.1.val.variableCount * bound :=
  twoEquivPinnedValue_natDegree_le M bound hbound
    source.val.1 source.pins source.diagonal diagonalRelation

/-- Canonical ascending coefficient row of the pinned polynomial value.
Its length is determined by the physical variable-count field. -/
noncomputable def pinnedTwoEquivCodeCoefficientRow
    (M : Fin k → Fin l → Polynomial ℤ)
    (bound : ℕ)
    (source : PinnedTwoEquivCode k l)
    (diagonalRelation : Fin k × Fin l → Prop) : List ℤ :=
  List.ofFn (fun t : Fin
    (source.val.1.val.1.val.variableCount * bound + 1) =>
    (pinnedTwoEquivCodeValue M source
      diagonalRelation).coeff t.val)

/-- The source-paid row reconstructs the entire pinned polynomial,
including the zero polynomial arising from contradictory pins. -/
theorem ascendingPolynomial_pinnedTwoEquivCodeCoefficientRow
    (M : Fin k → Fin l → Polynomial ℤ)
    (bound : ℕ)
    (hbound : ∀ i j, (M i j).natDegree ≤ bound)
    (source : PinnedTwoEquivCode k l)
    (diagonalRelation : Fin k × Fin l → Prop) :
    ascendingPolynomial
      (pinnedTwoEquivCodeCoefficientRow M bound source
        diagonalRelation) =
      pinnedTwoEquivCodeValue M source diagonalRelation := by
  apply Polynomial.ext
  intro index
  rw [ascendingPolynomial_coeff_getD]
  by_cases hindex :
      index < source.val.1.val.1.val.variableCount * bound + 1
  · have hlen : index <
        (pinnedTwoEquivCodeCoefficientRow M bound source
          diagonalRelation).length := by
      simpa [pinnedTwoEquivCodeCoefficientRow] using hindex
    rw [List.getElem?_eq_getElem hlen, Option.getD_some]
    simp only [pinnedTwoEquivCodeCoefficientRow,
      List.getElem_ofFn]
  · have hlen :
        (pinnedTwoEquivCodeCoefficientRow M bound source
          diagonalRelation).length ≤ index := by
      simpa [pinnedTwoEquivCodeCoefficientRow] using
        (show source.val.1.val.1.val.variableCount * bound + 1 ≤
          index by omega)
    rw [List.getElem?_eq_none hlen]
    simp only [Option.getD_none]
    exact (Polynomial.natDegree_le_iff_coeff_eq_zero.mp
      (pinnedTwoEquivCodeValue_natDegree_le M bound hbound
        source diagonalRelation) index (by omega)).symm

/-- The standard-TM2 fixed-point Horner machine recovers the pinned
integer matrix value from the exact polynomial coefficient response. -/
theorem fixedIntegerPolynomialEvalProgram_pinnedCode
    (B : Fin k → Fin l → Polynomial ℤ)
    (bound : ℕ)
    (hbound : ∀ i j, (B i j).natDegree ≤ bound)
    (source : PinnedTwoEquivCode k l)
    (diagonalRelation : Fin k × Fin l → Prop)
    (point : ℤ) :
    (SymPlGH.Complexity.Structured.fixedIntegerPolynomialEvalProgram
      point).run
        (pinnedTwoEquivCodeCoefficientRow B bound source
          diagonalRelation) =
      pinnedTwoEquivCodeValue
        (fun i j => Polynomial.eval point (B i j))
        source diagonalRelation := by
  rw [SymPlGH.Complexity.Structured.fixedIntegerPolynomialEvalProgram_correct,
    ascendingPolynomial_pinnedTwoEquivCodeCoefficientRow
      B bound hbound source diagonalRelation,
    pinnedTwoEquivCodeValue_eval]

end SymPlGH.Problem.GraphMatrix
