module

public import SymPlGH.Problem.Nonplanar.NonplanarCSPAssignmentRealizable
public import SymPlGH.Problem.Nonplanar.NonplanarCSPMarginalRowRecurrence

/-!
# The evaluator's list marginals are the original nonplanar marginals

The semantic Cai–Chen recurrence uses assignment prefixes as lists.
The finite-type row-class theorem uses `Fin`-indexed functions. This
bridge identifies the two exact sums for each checked original-language
input, including zero-arity factors and empty suffixes. It does not
construct the row tables or an evaluator machine.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH.Problem
open CSP
open scoped BigOperators Classical

variable {K : Type*} [Field K] {d : ℕ}

/-- The list marginal of a checked CSP instance over a suffix is its nonplanar marginal. -/
theorem rawListWeight_suffixMarginal_eq_nonplanarMarginal
    (L : WeightedLanguage K d)
    (input : CheckedRawCSP L)
    (front suffix : ℕ)
    (hcount : front + suffix = input.val.variableCount)
    (pre : Fin front → Fin d) :
    suffixMarginal (rawListWeight L input) suffix
      (List.ofFn pre) =
      input.val.nonplanarMarginal L input.property
        front suffix hcount pre := by
  calc
    suffixMarginal (rawListWeight L input) suffix
        (List.ofFn pre) =
      ∑ tail : Fin suffix → Fin d,
        rawListWeight L input
          (List.ofFn (Fin.append pre tail)) := by
            rw [suffixMarginal_eq_assignmentSum]
            simp only [List.ofFn_fin_append]
    _ = ∑ tail : Fin suffix → Fin d,
          (input.val.denoteWeighted L input.property).assignmentWeight
            (fun i => (Fin.append pre tail) (Fin.cast hcount.symm i)) := by
          apply Finset.sum_congr rfl
          intro tail _
          rw [List.ofFn_congr hcount (Fin.append pre tail)]
          exact rawListWeight_ofFn L input _
    _ = input.val.nonplanarMarginal L input.property
          front suffix hcount pre := rfl

end SymPlGH.Problem.CaiChen
