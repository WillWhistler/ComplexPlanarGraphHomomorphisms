module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuGramOriginalFieldInterpolation
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Homogeneous response of uniform binary linear replacements

The identity is independent of Holant incidence: each marked row may
read arbitrary ordered ports, including repeated edge names. The
unmarked weight contains every other vertex and every free circle.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped BigOperators

variable {K : Type*} [Field K]

/-- Contribution of a subset of marked rows: choose the first table
at precisely those positions, and the second table elsewhere. -/
def binaryUniformSubsetWeight {m : ℕ} (first second : Fin m → K)
    (selected : Finset (Fin m)) : K :=
  (∏ i ∈ selected, first i) * ∏ i ∈ selectedᶜ, second i

/-- Coefficient of the monomial with `j` first-table selections. -/
def binaryUniformHomogeneousCoefficient {m : ℕ}
    (first second : Fin m → K) (j : Fin (m + 1)) : K :=
  ∑ selected : Finset (Fin m),
    if selected.card = j.val then
      binaryUniformSubsetWeight first second selected else 0

/-- Uniform replacement at every marked position has an exact
homogeneous degree-`m` expansion for arbitrary entries. -/
theorem binaryUniformProduct_eq_homogeneous {m : ℕ}
    (first second : Fin m → K) (u v : K) :
    (∏ i : Fin m, (u * first i + v * second i)) =
      guoWilliamsDiagonalHomogeneousValue
        (binaryUniformHomogeneousCoefficient first second) u v := by
  classical
  rw [Finset.prod_add]
  simp only [guoWilliamsDiagonalHomogeneousValue,
    binaryUniformHomogeneousCoefficient, binaryUniformSubsetWeight,
    Finset.powerset_univ, Finset.sum_mul]
  simp only [Finset.compl_eq_univ_sdiff]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro selected _
  have hcard : selected.card ≤ m := by
    simpa using Finset.card_le_univ selected
  let index : Fin (m + 1) := ⟨selected.card, by omega⟩
  have hsum :
      (∑ j : Fin (m + 1),
        (if selected.card = j.val then
          (∏ i ∈ selected, first i) * ∏ i ∈ selectedᶜ, second i
         else 0) * u ^ j.val * v ^ (m - j.val)) =
        ((∏ i ∈ selected, first i) * ∏ i ∈ selectedᶜ, second i) *
          u ^ selected.card * v ^ (m - selected.card) := by
    simp only [ite_mul, zero_mul]
    have hmatch : ∀ j : Fin (m + 1),
        selected.card = j.val ↔ j = index := by
      intro j
      constructor
      · intro h
        apply Fin.ext
        exact h.symm
      · intro h
        subst j
        rfl
    simp_rw [hmatch]
    simp [index]
  simp only [Finset.compl_eq_univ_sdiff] at hsum
  rw [hsum]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_sdiff,
    Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  ring

/-- The same coefficients after summing every source assignment.
`base` contains all factors outside the marked binary rows. -/
def binaryUniformAssignmentCoefficient {m : ℕ} {A : Type*} [Fintype A]
    (base : A → K) (first second : A → Fin m → K)
    (j : Fin (m + 1)) : K :=
  ∑ assignment : A,
    base assignment * binaryUniformHomogeneousCoefficient
      (first assignment) (second assignment) j

/-- The source-wide partition value is homogeneous, with one common
coefficient vector for all uniform query samples. -/
theorem binaryUniformAssignmentSum_eq_homogeneous
    {m : ℕ} {A : Type*} [Fintype A]
    (base : A → K) (first second : A → Fin m → K) (u v : K) :
    (∑ assignment : A,
      base assignment *
        ∏ i : Fin m, (u * first assignment i + v * second assignment i)) =
      guoWilliamsDiagonalHomogeneousValue
        (binaryUniformAssignmentCoefficient base first second) u v := by
  classical
  simp only [binaryUniformProduct_eq_homogeneous,
    guoWilliamsDiagonalHomogeneousValue,
    binaryUniformAssignmentCoefficient, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro assignment _
  ring

end SymPlGH.Bridge
