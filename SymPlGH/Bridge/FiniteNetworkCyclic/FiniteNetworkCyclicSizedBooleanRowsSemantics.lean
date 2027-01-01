module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSizedBooleanBasis
public import SymPlGH.Problem.Matching.MatchingBoolIncidenceBridge
public import Mathlib.Data.ZMod.Basic

/-!
# Sparse cyclic rows and Boolean parity semantics

The source-paid dense row retains the exact `ZMod 2` equation of a
sparse numeric row. Every repeated term contributes separately to
the source sum and to the corresponding Boolean coefficient parity.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Problem.Matching
open SymPlGH.Algorithm.Pfaffian
open scoped BigOperators

private theorem oneSparseTerm_sum
    (count : ℕ) (term : ℕ × ℕ)
    (hindex : term.1 < count)
    (values : Fin count → ZMod 2)
    (lookup : ℕ → ZMod 2)
    (hlookup : ∀ index : Fin count,
      lookup index.val = values index) :
    (∑ index : Fin count,
      (if term.1 = index.val then
        (term.2 : ZMod 2) else 0) * values index) =
      (term.2 : ZMod 2) * lookup term.1 := by
  let chosen : Fin count := ⟨term.1, hindex⟩
  calc
    (∑ index : Fin count,
      (if term.1 = index.val then
        (term.2 : ZMod 2) else 0) * values index) =
        ∑ index : Fin count,
          if index = chosen then
            (term.2 : ZMod 2) * values index
          else 0 := by
            apply Finset.sum_congr rfl
            intro index _
            by_cases h : index = chosen
            · subst index
              simp [chosen]
            · have hneq : term.1 ≠ index.val := by
                intro heq
                apply h
                apply Fin.ext
                exact heq.symm
              simp [h, hneq]
    _ = (term.2 : ZMod 2) * values chosen := by simp
    _ = (term.2 : ZMod 2) * lookup term.1 := by
      rw [hlookup chosen]

private theorem sparseColumn_sum_dot
    (count : ℕ) (terms : List (ℕ × ℕ))
    (values : Fin count → ZMod 2)
    (lookup : ℕ → ZMod 2)
    (hlookup : ∀ index : Fin count,
      lookup index.val = values index)
    (hindices : ∀ term ∈ terms, term.1 < count) :
    (∑ index : Fin count,
      ((terms.map fun term =>
        if term.1 = index.val then
          (term.2 : ZMod 2) else 0).sum) *
        values index) =
      (terms.map fun term =>
        (term.2 : ZMod 2) * lookup term.1).sum := by
  induction terms with
  | nil => simp
  | cons term tail ih =>
      have hindex : term.1 < count :=
        hindices term (by simp)
      have htail : ∀ next ∈ tail, next.1 < count := by
        intro next hmem
        exact hindices next (by simp [hmem])
      simp only [List.map_cons, List.sum_cons,
        add_mul, Finset.sum_add_distrib]
      rw [oneSparseTerm_sum count term hindex
        values lookup hlookup,
        ih htail]

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
