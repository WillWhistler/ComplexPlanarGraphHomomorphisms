module

public import SymPlGH.Problem.Nonplanar.NonplanarCSPResponseSize
public import SymPlGH.Problem.Nonplanar.NonplanarCSPMarginalRowRecurrence
public import SymPlGH.Statement.CoordinateVariableProductSize

/-!
# Arithmetic coordinate bound for original-language CSP marginals

A suffix marginal is a sum of complete assignment weights from one
fixed language. The same common denominator as the full partition
function works for every split; only the number of summands changes.
No scalar evaluator or packet stack is used.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open scoped Classical BigOperators
open SymPlGH
open SymPlGH.Statement

/-- Every arity-correct suffix marginal has a common denominator and
numerator bound depending only on the fixed language and the original
CSP dimensions. -/
theorem rawListWeight_suffixMarginal_coordinateBound
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (input : CheckedRawCSP L)
    (k : ℕ) (pre : List (Fin d))
    (hcount : pre.length + k =
      input.val.variableCount) :
    P.CoordinateBound
      ((commonDenominator (P.heightValues L.fieldValues)) ^
        (input.val.constraints.length + 1))
      (d ^ k *
        (commonNumeratorBound (P.heightValues L.fieldValues) *
          (P.dimension * commonNumeratorBound
            (P.heightValues L.fieldValues)) ^
              input.val.constraints.length))
      (suffixMarginal (rawListWeight L input) k pre) := by
  classical
  let values := P.heightValues L.fieldValues
  let D := commonDenominator values
  let B := commonNumeratorBound values
  let m := input.val.constraints.length
  have hproduct (extension : Fin k → Fin d) :
      P.CoordinateBound (D ^ (m + 1))
        (B * (P.dimension * B) ^ m)
        (rawListWeight L input
          (pre ++ List.ofFn extension)) := by
    let word := pre ++ List.ofFn extension
    have hlen : word.length =
        input.val.variableCount := by
      simp only [word, List.length_append, List.length_ofFn]
      exact hcount
    let assignment : Fin input.val.variableCount → Fin d :=
      fun index => word.get (Fin.cast hlen.symm index)
    have hweights :=
      P.coordinateBound_listProd L.fieldValues
        (input.val.assignmentWeights L input.property assignment)
        (fun value hvalue =>
          input.val.assignmentWeights_mem L input.property
            assignment hvalue)
    have hterm : rawListWeight L input word =
        (input.val.denoteWeighted L input.property).assignmentWeight
          assignment := by
      simp only [rawListWeight, hlen, dite_true]
      rfl
    rw [hterm,
      input.val.assignmentWeight_eq_assignmentWeights_prod
        L input.property assignment]
    simpa only [input.val.assignmentWeights_length] using
      hweights
  have hsum := Presentation.CoordinateBound.finset_sum P
    (Finset.univ : Finset (Fin k → Fin d))
    (fun extension =>
      rawListWeight L input (pre ++ List.ofFn extension))
    (D ^ (m + 1)) (B * (P.dimension * B) ^ m)
    (pow_pos (commonDenominator_pos values) _)
    (by intro extension _; exact hproduct extension)
  rw [suffixMarginal_eq_assignmentSum]
  simpa [values, D, B, m, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin] using hsum

end SymPlGH.Problem.CaiChen
