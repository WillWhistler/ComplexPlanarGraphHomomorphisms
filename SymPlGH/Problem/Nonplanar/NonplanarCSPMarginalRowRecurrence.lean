module

public import SymPlGH.Problem.Nonplanar.NonplanarCSPPurificationFiniteQuery

/-!
# Cai–Chen's marginal-row evaluator: semantic recurrence

This proves the final value part of Cai–Chen Lemma 22 for a **supplied**
exact row representation of the original CSP function. The code does not
construct the row classes or their Mal'tsev witnesses, and `computeF` is a
mathematical recursion rather than a costed TM2 program. The row certificate
includes zero rows, nonzero normalized pivots, and no restriction on the
sum of a nonzero row.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen
open scoped BigOperators

variable {K : Type*} [CommSemiring K] {d : ℕ}

/-- Sum out `k` ordered suffix variables. The recursion is only a
semantic definition; the final evaluator never enumerates these sums. -/
def suffixMarginal (F : List (Fin d) → K) : ℕ → List (Fin d) → K
  | 0, pre => F pre
  | k + 1, pre =>
      ∑ c : Fin d, suffixMarginal F k (pre ++ [c])

/-- The recursive marginal sums agree with the ordinary assignment sum. -/
theorem suffixMarginal_eq_assignmentSum (F : List (Fin d) → K)
    (k : ℕ) (pre : List (Fin d)) :
    suffixMarginal F k pre =
      ∑ assignment : Fin k → Fin d,
        F (pre ++ List.ofFn assignment) := by
  induction k generalizing pre with
  | zero =>
      simp [suffixMarginal]
  | succ k ih =>
      rw [suffixMarginal]
      simp_rw [ih]
      rw [← Fintype.sum_prod_type
        (fun pair : Fin d × (Fin k → Fin d) =>
          F (pre ++ [pair.1] ++ List.ofFn pair.2))]
      apply Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k+1) => Fin d))
      intro pair
      simp [List.append_assoc]

end SymPlGH.Problem.CaiChen

namespace SymPlGH.Problem.CaiChen

open SymPlGH.Problem
open SymPlGH.Problem.CSP

/-- The weight of a list assignment for a checked public CSP code. Lists
of a different length are sent to zero; only exact-length lists occur in
the evaluator theorem. -/
noncomputable def rawListWeight {K : Type*} [CommSemiring K] {d : ℕ}
    (L : WeightedLanguage K d) (input : CheckedRawCSP L)
    (values : List (Fin d)) : K :=
  if h : values.length = input.val.variableCount then
    (input.val.denoteWeighted L input.property).assignmentWeight
      (fun i => values.get (Fin.cast h.symm i))
  else 0

/-- The list view gives exactly the original CSP assignment weight. -/
theorem rawListWeight_ofFn {K : Type*} [CommSemiring K] {d : ℕ}
    (L : WeightedLanguage K d) (input : CheckedRawCSP L)
    (assignment : Fin input.val.variableCount → Fin d) :
    rawListWeight L input (List.ofFn assignment) =
      (input.val.denoteWeighted L input.property).assignmentWeight
        assignment := by
  simp only [rawListWeight, List.length_ofFn, dite_true]
  congr 1
  funext i
  rw [List.get_ofFn]
  apply congrArg assignment
  apply Fin.ext
  rfl

end SymPlGH.Problem.CaiChen

namespace SymPlGH.Problem.CaiChen

/-- Complete exact row data for every marginal of one input function.
`classOf = none` means the whole row is zero. A selected class has a
nonzero pivot, normalized vector, and exact proportionality at every
coordinate. The class bound is recorded, but is not needed for semantic
correctness; it bounds the polynomial evaluator. -/
structure ExactRows (K : Type*) [CommSemiring K] (d n : ℕ)
    (F : List (Fin d) → K) where
  classCount : ℕ → ℕ
  classCount_le : ∀ t, 2 ≤ t → t ≤ n → classCount t ≤ d
  vector : (t : ℕ) → Fin (classCount t) → Fin d → K
  pivot : (t : ℕ) → Fin (classCount t) → Fin d
  pivot_one : ∀ t j, vector t j (pivot t j) = 1
  classOf : (t : ℕ) → List (Fin d) → Option (Fin (classCount t))
  row_zero : ∀ (pre : List (Fin d)) (k : ℕ),
    1 ≤ pre.length →
    pre.length + k + 1 = n →
    classOf (pre.length + 1) pre = none →
    ∀ c : Fin d, suffixMarginal F k (pre ++ [c]) = 0
  row_some : ∀ (pre : List (Fin d)) (k : ℕ),
    1 ≤ pre.length →
    pre.length + k + 1 = n →
    ∀ (j : Fin (classCount (pre.length + 1))),
    classOf (pre.length + 1) pre = some j →
    ∀ c : Fin d,
      suffixMarginal F k (pre ++ [c]) =
        suffixMarginal F k (pre ++ [pivot (pre.length + 1) j]) *
          vector (pre.length + 1) j c
  row_pivot_ne_zero : ∀ (pre : List (Fin d)) (k : ℕ),
    1 ≤ pre.length →
    pre.length + k + 1 = n →
    ∀ (j : Fin (classCount (pre.length + 1))),
    classOf (pre.length + 1) pre = some j →
    suffixMarginal F k (pre ++ [pivot (pre.length + 1) j]) ≠ 0

/-- Cai–Chen Figure 1, with the exact row selector supplied. -/
def computeF {K : Type*} [CommSemiring K] {d n : ℕ}
    {F : List (Fin d) → K} (rows : ExactRows K d n F) :
    ℕ → List (Fin d) → K
  | 0, pre => F pre
  | k + 1, pre =>
      match rows.classOf (pre.length + 1) pre with
      | none => 0
      | some j =>
          computeF rows k (pre ++ [rows.pivot (pre.length + 1) j]) *
            ∑ c : Fin d, rows.vector (pre.length + 1) j c

/-- Direct nullary evaluation at `n=0`; otherwise sum the `d` first
coordinate marginals. For `n=1`, each `computeF` call is a base call. -/
def finalValue {K : Type*} [CommSemiring K] {d n : ℕ}
    {F : List (Fin d) → K} (rows : ExactRows K d n F) : K :=
  match n with
  | 0 => computeF rows 0 []
  | k + 1 => ∑ c : Fin d, computeF rows k [c]

/-- With no suffix variables, the final value of the rows is the function value at the empty tuple. -/
@[simp] theorem finalValue_zero {K : Type*} [CommSemiring K]
    {d : ℕ} {F : List (Fin d) → K}
    (rows : ExactRows K d 0 F) : finalValue rows = F [] := rfl

/-- With one suffix variable, the final value of the rows is the sum of the function over that
    variable. -/
@[simp] theorem finalValue_one {K : Type*} [CommSemiring K]
    {d : ℕ} {F : List (Fin d) → K}
    (rows : ExactRows K d 1 F) :
    finalValue rows = ∑ c : Fin d, F [c] := rfl

open SymPlGH.Problem

end SymPlGH.Problem.CaiChen
