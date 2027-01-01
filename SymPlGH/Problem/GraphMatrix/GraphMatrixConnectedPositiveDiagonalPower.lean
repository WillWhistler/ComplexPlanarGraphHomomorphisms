module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixSymmetricSupportComponent
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Combinatorics.Quiver.Path.Vertices

@[expose] public section

attribute [local simp] Function.swap

/-!
# Positive powers from connected support and positive diagonal

A nonnegative symmetric matrix whose support is connected and whose
diagonal is positive has a single strictly positive matrix power.
The exponent is fixed by the finite matrix, so subdivision by that
many edges remains a fixed-size graph operation.
-/

namespace SymPlGH.Problem.GraphMatrix

private theorem pow_entry_pos_succ
    {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hnonneg : ∀ i j, 0 ≤ A i j)
    {k : ℕ} {i j : Fin n}
    (hpow : 0 < (A ^ k) i j)
    (hdiag : 0 < A j j) :
    0 < (A ^ (k + 1)) i j := by
  rw [pow_succ, Matrix.mul_apply]
  apply Finset.sum_pos' (fun x _ => mul_nonneg (Matrix.pow_apply_nonneg hnonneg k i x)
    (hnonneg x j))
  exact ⟨j, Finset.mem_univ _, mul_pos hpow hdiag⟩

private theorem pow_entry_pos_of_le
    {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hnonneg : ∀ i j, 0 ≤ A i j)
    (hdiag : ∀ i, 0 < A i i)
    {k m : ℕ} (hkm : k ≤ m) {i j : Fin n}
    (hpow : 0 < (A ^ k) i j) :
    0 < (A ^ m) i j := by
  induction m, hkm using Nat.le_induction with
  | base => exact hpow
  | succ m _ ih => exact pow_entry_pos_succ A hnonneg ih (hdiag j)

private theorem exists_pow_entry_pos_of_path
    {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hnonneg : ∀ i j, 0 ≤ A i j)
    (hdiag : ∀ i, 0 < A i i)
    {i j : Fin n}
    (hpath : Relation.ReflTransGen (SymmetricSupportAdj A) i j) :
    ∃ k : ℕ, 0 < (A ^ k) i j := by
  induction hpath with
  | refl =>
      exact ⟨1, by simpa using hdiag i⟩
  | tail hreach hedge ih =>
      rename_i middle last
      have hedgePos : 0 < A middle last :=
        lt_of_le_of_ne (hnonneg middle last) (Ne.symm hedge)
      obtain ⟨k, hk⟩ := ih
      refine ⟨k + 1, ?_⟩
      rw [pow_succ, Matrix.mul_apply]
      apply Finset.sum_pos' (fun x _ => mul_nonneg
        (Matrix.pow_apply_nonneg hnonneg _ i x) (hnonneg x last))
      exact ⟨middle, Finset.mem_univ _, mul_pos hk hedgePos⟩

/-- A connected nonnegative symmetric matrix with a positive diagonal
has an entrywise positive ordinary matrix power. -/
theorem exists_positive_matrix_power_of_connected_positive_diagonal
    {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hsymm : ∀ i j, A i j = A j i)
    (hnonneg : ∀ i j, 0 ≤ A i j)
    (hdiag : ∀ i, 0 < A i i)
    (root : Fin n)
    (hconnected : symmetricSupportComponent A root = Set.univ) :
    ∃ k : ℕ, 0 < k ∧ ∀ i j, 0 < (A ^ k) i j := by
  have hpaths : ∀ i j : Fin n,
      Relation.ReflTransGen (SymmetricSupportAdj A) i j := by
    intro i j
    have hi : i ∈ symmetricSupportComponent A root := by rw [hconnected]; trivial
    have hj : j ∈ symmetricSupportComponent A root := by rw [hconnected]; trivial
    exact symmetricSupportComponent_connected A hsymm root ⟨i, hi⟩ ⟨j, hj⟩
  let exponent (p : Fin n × Fin n) : ℕ :=
    Classical.choose (exists_pow_entry_pos_of_path A hnonneg hdiag (hpaths p.1 p.2))
  have hexponent (p : Fin n × Fin n) :
      0 < (A ^ exponent p) p.1 p.2 :=
    Classical.choose_spec (exists_pow_entry_pos_of_path A hnonneg hdiag (hpaths p.1 p.2))
  let bound := (Finset.univ : Finset (Fin n × Fin n)).sup exponent
  refine ⟨bound + 1, Nat.succ_pos _, ?_⟩
  intro i j
  have hle : exponent (i, j) ≤ bound :=
    Finset.le_sup (Finset.mem_univ (i, j))
  exact pow_entry_pos_of_le A hnonneg hdiag
    (Nat.le_succ_of_le hle) (hexponent (i, j))

private theorem rank_pow_two_of_symmetric
    {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hsymm : ∀ i j, A i j = A j i) (t : ℕ) :
    (A ^ (2 ^ t)).rank = A.rank := by
  have htranspose : A.transpose = A := by
    ext i j
    exact hsymm j i
  induction t with
  | zero => simp
  | succ t ih =>
      have hpowTranspose : (A ^ (2 ^ t)).transpose = A ^ (2 ^ t) := by
        rw [Matrix.transpose_pow, htranspose]
      have hpower : A ^ (2 ^ (t + 1)) =
          (A ^ (2 ^ t)) * (A ^ (2 ^ t)) := by
        rw [pow_succ, pow_mul, pow_two]
      calc
        (A ^ (2 ^ (t + 1))).rank =
            ((A ^ (2 ^ t)).transpose * A ^ (2 ^ t)).rank := by
              rw [hpower, hpowTranspose]
        _ = (A ^ (2 ^ t)).rank := Matrix.rank_transpose_mul_self _
        _ = A.rank := ih

/-- A power of two can be chosen positive while retaining the rank
of the original symmetric matrix. -/
theorem exists_positive_rank_preserving_two_power_of_connected_positive_diagonal
    {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hsymm : ∀ i j, A i j = A j i)
    (hnonneg : ∀ i j, 0 ≤ A i j)
    (hdiag : ∀ i, 0 < A i i)
    (root : Fin n)
    (hconnected : symmetricSupportComponent A root = Set.univ) :
    ∃ t : ℕ,
      (∀ i j, 0 < (A ^ (2 ^ t)) i j) ∧
      (A ^ (2 ^ t)).rank = A.rank := by
  obtain ⟨m, _, hpos⟩ :=
    exists_positive_matrix_power_of_connected_positive_diagonal
      A hsymm hnonneg hdiag root hconnected
  refine ⟨m, ?_,
    rank_pow_two_of_symmetric A hsymm m⟩
  intro i j
  exact pow_entry_pos_of_le A hnonneg hdiag
    (Nat.lt_two_pow_self (n := m)).le (hpos i j)

end SymPlGH.Problem.GraphMatrix
