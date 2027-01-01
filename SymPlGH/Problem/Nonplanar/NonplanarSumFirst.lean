module

public import SymPlGH.Problem.Nonplanar.NonplanarFrame

/-!
# Summing the first variable of a nonplanar constraint

Reindexing moves the first argument to the last slot, where the
nonplanar frame's summation constructor applies. This is the exact
semantic operation used by the invariant Gram arity descent.
-/

@[expose] public section

namespace SymPlGH.Problem

open scoped BigOperators

variable {K : Type*} [Field K] {d n : ℕ}

/-- Move the original first argument into the last summation slot. -/
def firstToLastIndex (n : ℕ) : Fin (n + 1) → Fin (n + 1) :=
  Fin.cases (Fin.last n) (fun i => i.castSucc)

/-- Moving the first index to the last turns appending a colour at the end into prepending it. -/
theorem snoc_firstToLastIndex_eq_cons
    (row : Fin n → Fin d) (colour : Fin d) :
    Fin.snoc row colour ∘ firstToLastIndex n =
      Fin.cons colour row := by
  funext i
  cases i using Fin.cases with
  | zero => simp [firstToLastIndex]
  | succ i => simp [firstToLastIndex]

/-- Sum the first argument of a weighted function. -/
def nonplanarSumFirst
    (f : (Fin (n + 1) → Fin d) → K) :
    (Fin n → Fin d) → K :=
  fun row => ∑ colour : Fin d, f (Fin.cons colour row)

/-- The first-coordinate marginal is in the nonplanar semantic
closure whenever the original function is. -/
theorem NonplanarRealizable.sum_first
    (L : WeightedLanguage K d)
    {f : (Fin (n + 1) → Fin d) → K}
    (hf : NonplanarRealizable L (n + 1) f) :
    NonplanarRealizable L n (nonplanarSumFirst f) := by
  have hshift : NonplanarRealizable L (n + 1)
      (fun assignment => f (assignment ∘ firstToLastIndex n)) :=
    hf.reindex (firstToLastIndex n)
  have hsum := hshift.sumLast
  change NonplanarRealizable L n
    (fun row => ∑ colour : Fin d, f (Fin.cons colour row))
  simpa only [snoc_firstToLastIndex_eq_cons] using hsum

end SymPlGH.Problem
