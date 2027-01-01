module

public import SymPlGH.Core.Rational.RationalNormalizedUnitRow
public import Mathlib.Data.Matrix.Mul

/-!
# Finite basic LP for network tuple masses

Each variable is one allowed local tuple at an occurrence. Every
occurrence has total mass one, and the two marginal distributions at
each wire agree. The label type here is a single finite index set;
sorted applications use tags so a wire compares only its own sort.

The source-relative support machine expects total mass one across
all variables. For a network with `v > 0` occurrences we pool the
ordinary BLP masses by dividing each by `v`; the per-occurrence
normalization becomes `1/v` and the global mass becomes one.
-/

@[expose] public section

namespace SymPlGH.Core

open Matrix
open scoped Classical BigOperators

variable {v e n a : ℕ}

/-- Finite data for the BLP equations after allowed tuples have been
enumerated. Loop tuples must already have matching labels at both
ends, as in the loop-restricted domains. -/
structure FiniteNetworkBasicLP (v e n a : ℕ) where
  occurrence : Fin n → Fin v
  positiveEnd : Fin e → Fin v
  negativeEnd : Fin e → Fin v
  positiveLabel : Fin e → Fin n → Fin a
  negativeLabel : Fin e → Fin n → Fin a
  loopConsistent :
    ∀ wire : Fin e, ∀ tuple : Fin n,
      positiveEnd wire = negativeEnd wire →
      occurrence tuple = positiveEnd wire →
      positiveLabel wire tuple = negativeLabel wire tuple

namespace FiniteNetworkBasicLP

variable (D : FiniteNetworkBasicLP v e n a)

/-- The coefficient of a variable in one occurrence normalization. -/
def occurrenceCoefficient (vertex : Fin v) (tuple : Fin n) : ℚ :=
  if D.occurrence tuple = vertex then 1 else 0

/-- The positive-end coefficient of one wire/label marginal. -/
def positiveCoefficient (wire : Fin e) (label : Fin a)
    (tuple : Fin n) : ℚ :=
  if D.occurrence tuple = D.positiveEnd wire ∧
      D.positiveLabel wire tuple = label then 1 else 0

/-- The negative-end coefficient of one wire/label marginal. -/
def negativeCoefficient (wire : Fin e) (label : Fin a)
    (tuple : Fin n) : ℚ :=
  if D.occurrence tuple = D.negativeEnd wire ∧
      D.negativeLabel wire tuple = label then 1 else 0

/-- The wire marginal-difference row. -/
def marginalCoefficient (wire : Fin e) (label : Fin a)
    (tuple : Fin n) : ℚ :=
  D.positiveCoefficient wire label tuple -
    D.negativeCoefficient wire label tuple

/-- Per-occurrence normalization rows followed by all wire/label
marginal-difference rows in row-major order. -/
def pooledMatrix : Matrix (Fin (v + e * a)) (Fin n) ℚ :=
  fun row tuple =>
    Fin.append
      (fun vertex : Fin v => D.occurrenceCoefficient vertex tuple)
      (fun wireLabel : Fin (e * a) =>
        D.marginalCoefficient
          (finProdFinEquiv.symm wireLabel).1
          (finProdFinEquiv.symm wireLabel).2 tuple) row

/-- Each occurrence has pooled mass `1/v`; marginal differences
have right-hand side zero. -/
def pooledRHS (_D : FiniteNetworkBasicLP v e n a) :
    Fin (v + e * a) → ℚ :=
  Fin.append (fun _ : Fin v => (v : ℚ)⁻¹)
    (fun _ : Fin (e * a) => 0)

/-- The ordinary unscaled BLP conditions. -/
def RawFeasible (weights : Fin n → ℚ) : Prop :=
  (∀ tuple, 0 ≤ weights tuple) ∧
  (∀ vertex : Fin v,
    (∑ tuple : Fin n,
      if D.occurrence tuple = vertex then weights tuple else 0) = 1) ∧
  (∀ wire : Fin e, ∀ label : Fin a,
    (∑ tuple : Fin n,
      if D.occurrence tuple = D.positiveEnd wire ∧
          D.positiveLabel wire tuple = label then
        weights tuple else 0) =
    (∑ tuple : Fin n,
      if D.occurrence tuple = D.negativeEnd wire ∧
          D.negativeLabel wire tuple = label then
        weights tuple else 0))

/-- The pooled nonnegative system accepted by the normalized
source-relative support machinery. -/
def PooledFeasible (weights : Fin n → ℚ) : Prop :=
  (∀ tuple, 0 ≤ weights tuple) ∧
  D.pooledMatrix.mulVec weights = D.pooledRHS ∧
  (∑ tuple : Fin n, weights tuple) = 1

/-- An occurrence row measures exactly its pooled tuple mass. -/
theorem pooledMatrix_occurrenceRow
    (vertex : Fin v) (weights : Fin n → ℚ) :
    (D.pooledMatrix.mulVec weights)
        (Fin.castAdd (e * a) vertex) =
      ∑ tuple : Fin n,
        if D.occurrence tuple = vertex then weights tuple else 0 := by
  simp [Matrix.mulVec, dotProduct, pooledMatrix,
    occurrenceCoefficient]

/-- A wire/label row is the difference of its two pooled marginals. -/
theorem pooledMatrix_marginalRow
    (wire : Fin e) (label : Fin a)
    (weights : Fin n → ℚ) :
    (D.pooledMatrix.mulVec weights)
        (Fin.natAdd v (finProdFinEquiv (wire, label))) =
      (∑ tuple : Fin n,
        if D.occurrence tuple = D.positiveEnd wire ∧
            D.positiveLabel wire tuple = label then
          weights tuple else 0) -
      (∑ tuple : Fin n,
        if D.occurrence tuple = D.negativeEnd wire ∧
            D.negativeLabel wire tuple = label then
          weights tuple else 0) := by
  have hpair :
      finProdFinEquiv.symm (finProdFinEquiv (wire, label)) =
        (wire, label) := Equiv.symm_apply_apply _ _
  simp only [Matrix.mulVec, dotProduct, pooledMatrix,
    Fin.append_right, hpair, marginalCoefficient,
    sub_mul, Finset.sum_sub_distrib]
  simp [positiveCoefficient, negativeCoefficient]

/-- The pooled matrix equations are precisely occurrence
normalization and equality of the two wire marginals. -/
theorem pooledMatrix_mulVec_iff
    (weights : Fin n → ℚ) :
    D.pooledMatrix.mulVec weights = D.pooledRHS ↔
      (∀ vertex : Fin v,
        (∑ tuple : Fin n,
          if D.occurrence tuple = vertex then weights tuple else 0) =
            (v : ℚ)⁻¹) ∧
      (∀ wire : Fin e, ∀ label : Fin a,
        (∑ tuple : Fin n,
          if D.occurrence tuple = D.positiveEnd wire ∧
              D.positiveLabel wire tuple = label then
            weights tuple else 0) =
        (∑ tuple : Fin n,
          if D.occurrence tuple = D.negativeEnd wire ∧
              D.negativeLabel wire tuple = label then
            weights tuple else 0)) := by
  constructor
  · intro h
    constructor
    · intro vertex
      have hrow := congrFun h (Fin.castAdd (e * a) vertex)
      simpa only [D.pooledMatrix_occurrenceRow,
        pooledRHS, Fin.append_left] using hrow
    · intro wire label
      have hrow := congrFun h
        (Fin.natAdd v (finProdFinEquiv (wire, label)))
      rw [D.pooledMatrix_marginalRow] at hrow
      simpa only [pooledRHS, Fin.append_right,
        sub_eq_zero] using hrow
  · rintro ⟨hnormalize, hmarginal⟩
    funext row
    induction row using Fin.addCases with
    | left vertex =>
        simpa only [D.pooledMatrix_occurrenceRow,
          pooledRHS, Fin.append_left] using hnormalize vertex
    | right wireLabel =>
        let pair := finProdFinEquiv.symm wireLabel
        have hrow := hmarginal pair.1 pair.2
        have hindex : finProdFinEquiv pair = wireLabel :=
          Equiv.apply_symm_apply _ _
        rw [← hindex]
        rcases pair with ⟨wire, label⟩
        rw [D.pooledMatrix_marginalRow]
        simpa only [pooledRHS, Fin.append_right,
          sub_eq_zero] using hrow

/-- Summing the occurrence masses counts every tuple variable once. -/
theorem sum_occurrenceMass
    (weights : Fin n → ℚ) :
    (∑ vertex : Fin v,
      ∑ tuple : Fin n,
        if D.occurrence tuple = vertex then weights tuple else 0) =
      ∑ tuple : Fin n, weights tuple := by
  rw [Finset.sum_comm]
  simp

/-- A raw BLP point has total mass equal to the number of
occurrences. -/
theorem RawFeasible_totalMass
    (weights : Fin n → ℚ)
    (h : D.RawFeasible weights) :
    (∑ tuple : Fin n, weights tuple) = v := by
  calc
    (∑ tuple : Fin n, weights tuple) =
        ∑ vertex : Fin v,
          ∑ tuple : Fin n,
            if D.occurrence tuple = vertex then weights tuple else 0 :=
      (D.sum_occurrenceMass weights).symm
    _ = ∑ _vertex : Fin v, (1 : ℚ) := by
      apply Finset.sum_congr rfl
      intro vertex _
      exact h.2.1 vertex
    _ = v := by simp

/-- Divide every ordinary local mass by the number of occurrences. -/
def pool (_D : FiniteNetworkBasicLP v e n a)
    (weights : Fin n → ℚ) : Fin n → ℚ :=
  fun tuple => weights tuple / (v : ℚ)

/-- Undo pooling of an LP point. -/
def unpool (_D : FiniteNetworkBasicLP v e n a)
    (weights : Fin n → ℚ) : Fin n → ℚ :=
  fun tuple => (v : ℚ) * weights tuple

private theorem sum_if_pool
    (predicate : Fin n → Prop)
    [DecidablePred predicate]
    (weights : Fin n → ℚ) :
    (∑ tuple : Fin n,
      if predicate tuple then D.pool weights tuple else 0) =
      (∑ tuple : Fin n,
        if predicate tuple then weights tuple else 0) / (v : ℚ) := by
  rw [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro tuple _
  by_cases h : predicate tuple <;> simp [pool, h, div_eq_mul_inv]

/-- A standard BLP point pools to a nonnegative unit-mass system
with the same marginal equations. -/
theorem RawFeasible.pool
    (hv : 0 < v) (weights : Fin n → ℚ)
    (h : D.RawFeasible weights) :
    D.PooledFeasible (D.pool weights) := by
  have hcast : (v : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hv
  have hpos : (0 : ℚ) < v := by exact_mod_cast hv
  refine ⟨?_, (D.pooledMatrix_mulVec_iff _).mpr ?_, ?_⟩
  · intro tuple
    exact div_nonneg (h.1 tuple) hpos.le
  · constructor
    · intro vertex
      rw [D.sum_if_pool
        (fun tuple => D.occurrence tuple = vertex) weights,
        h.2.1 vertex]
      simp
    · intro wire label
      rw [D.sum_if_pool
        (fun tuple =>
          D.occurrence tuple = D.positiveEnd wire ∧
          D.positiveLabel wire tuple = label) weights,
        D.sum_if_pool
        (fun tuple =>
          D.occurrence tuple = D.negativeEnd wire ∧
          D.negativeLabel wire tuple = label) weights,
        h.2.2 wire label]
  · calc
      (∑ tuple : Fin n, D.pool weights tuple) =
          (∑ tuple : Fin n, weights tuple) / (v : ℚ) := by
        change (∑ tuple : Fin n, weights tuple / (v : ℚ)) =
          (∑ tuple : Fin n, weights tuple) / (v : ℚ)
        simp only [div_eq_mul_inv, Finset.sum_mul]
      _ = 1 := by
        simp [D.RawFeasible_totalMass weights h, hcast]

private theorem sum_if_unpool
    (predicate : Fin n → Prop)
    [DecidablePred predicate]
    (weights : Fin n → ℚ) :
    (∑ tuple : Fin n,
      if predicate tuple then D.unpool weights tuple else 0) =
      (v : ℚ) *
        (∑ tuple : Fin n,
          if predicate tuple then weights tuple else 0) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro tuple _
  by_cases h : predicate tuple <;> simp [unpool, h]

/-- A pooled feasible point unpools to an ordinary BLP point. -/
theorem PooledFeasible.unpool
    (hv : 0 < v) (weights : Fin n → ℚ)
    (h : D.PooledFeasible weights) :
    D.RawFeasible (D.unpool weights) := by
  have hcast : (v : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hv
  have hpos : (0 : ℚ) < v := by exact_mod_cast hv
  obtain ⟨hnonneg, hmatrix, _⟩ := h
  obtain ⟨hnormalize, hmarginal⟩ :=
    (D.pooledMatrix_mulVec_iff weights).mp hmatrix
  refine ⟨?_, ?_, ?_⟩
  · intro tuple
    exact mul_nonneg hpos.le (hnonneg tuple)
  · intro vertex
    rw [D.sum_if_unpool
      (fun tuple => D.occurrence tuple = vertex) weights,
      hnormalize vertex]
    simp [hcast]
  · intro wire label
    rw [D.sum_if_unpool
      (fun tuple =>
        D.occurrence tuple = D.positiveEnd wire ∧
        D.positiveLabel wire tuple = label) weights,
      D.sum_if_unpool
      (fun tuple =>
        D.occurrence tuple = D.negativeEnd wire ∧
        D.negativeLabel wire tuple = label) weights,
      hmarginal wire label]

end FiniteNetworkBasicLP

end SymPlGH.Core
