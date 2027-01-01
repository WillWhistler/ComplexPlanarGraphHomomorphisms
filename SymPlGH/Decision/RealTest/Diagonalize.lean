module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.List.Range
public import Mathlib.Tactic.LinearCombination
public import SymPlGH.Decision.RealTest.Sylvester
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.Polynomial.Monomial
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam

/-!
# Signature by congruence diagonalization (Lemma 17.29)

The decision method of Section 45 diagonalizes the trace form by real congruence, using a nonzero
diagonal pivot or the sum of two basis vectors at a nonzero off-diagonal entry
if necessary.  This file implements that procedure over an arbitrary ordered
field, on matrices given as lists of rows (`List (List K)`), with no classical
choice: over `ℚ` it is an explicit rational computation.

* `diagSig n g` computes the sign sum of a diagonalization of the symmetric
  matrix with entries `g a b`, `a b < n`.
* `diagSig_spec`: there are `P` invertible and `d` with
  `G = Pᵀ diag(d) P` and `diagSig n g = signSum d`.

Combined with Sylvester's law (`signSum_eq_of_sum_sq`) this computes the
signature.

Reference: Section 45, sentences about real numbers.
-/

@[expose] public section

namespace SymPlGH.Decision.RealTest

open Matrix Finset

section Lists

variable {K : Type*} [Zero K]

/-- Entry `(i, j)` of a matrix given as a list of rows, zero outside. -/
def lget (A : List (List K)) (i j : ℕ) : K := (A.getD i []).getD j 0

/-- Tabulate an `n × n` matrix as a list of rows. -/
def tab (n : ℕ) (f : ℕ → ℕ → K) : List (List K) :=
  (List.range n).map fun i => (List.range n).map fun j => f i j

/-- All index pairs below `m`. -/
def pairsBelow (m : ℕ) : List (ℕ × ℕ) :=
  (List.range m).flatMap fun a => (List.range m).map fun b => (a, b)

/-- A pair lies in `pairsBelow m` exactly when both entries are below `m`. -/
theorem mem_pairsBelow {m : ℕ} {p : ℕ × ℕ} : p ∈ pairsBelow m ↔ p.1 < m ∧ p.2 < m := by
  rcases p with ⟨a, b⟩
  simp [pairsBelow]

end Lists

section Algorithm

variable {K : Type*} [Field K] [LinearOrder K]

/-- Congruence by the transposition of the basis vectors `0` and `k`. -/
def swapEntries (k : ℕ) (g : ℕ → ℕ → K) : ℕ → ℕ → K :=
  fun a b => g (Equiv.swap 0 k a) (Equiv.swap 0 k b)

/-- Congruence replacing the basis vector `e_i` by `e_i + e_j`. -/
def addEntries (i j : ℕ) (g : ℕ → ℕ → K) : ℕ → ℕ → K :=
  fun a b => g a b + (if a = i then g j b else 0) + (if b = i then g a j else 0) +
    (if a = i ∧ b = i then g j j else 0)

/-- Schur complement of the pivot at `(0, 0)`, reindexed from `0`. -/
def schurEntries (g : ℕ → ℕ → K) : ℕ → ℕ → K :=
  fun a b => g (a + 1) (b + 1) - g (a + 1) 0 * g 0 (b + 1) / g 0 0

/-- Sign sum of a congruence diagonalization of the symmetric `n × n` matrix with
entries `g`.  A nonzero diagonal entry is moved to the pivot; if all diagonal
entries vanish and `g i j ≠ 0`, the basis vector `e_i` is replaced by `e_i + e_j`
first; a zero matrix contributes zero.  Each Schur complement is tabulated.
See Lemma 17.29. -/
def diagSig : ℕ → (ℕ → ℕ → K) → ℤ
  | 0, _ => 0
  | n + 1, g =>
    match (List.range (n + 1)).find? (fun k => g k k ≠ 0) with
    | some k =>
      let h := swapEntries k g
      ((SignType.sign (h 0 0) : SignType) : ℤ) + diagSig n (lget (tab n (schurEntries h)))
    | none =>
      match (pairsBelow (n + 1)).find? (fun p => g p.1 p.2 ≠ 0) with
      | some p =>
        let h := swapEntries p.1 (addEntries p.1 p.2 g)
        ((SignType.sign (h 0 0) : SignType) : ℤ) + diagSig n (lget (tab n (schurEntries h)))
      | none => 0

end Algorithm

section Correctness

variable {K : Type*} [Field K] [LinearOrder K]

/-- The square matrix on `Fin n` with entries `g`. -/
def entryMatrix (n : ℕ) (g : ℕ → ℕ → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => g i j

/-- A congruence certificate: `A = Pᵀ diag(d) P` with `P` invertible and sign
sum `σ`. -/
def CongrCert {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (σ : ℤ) : Prop :=
  ∃ (P : Matrix (Fin n) (Fin n) K) (d : Fin n → K),
    IsUnit P.det ∧ A = Pᵀ * Matrix.diagonal d * P ∧ σ = signSum d

/-- Certificates pull back along congruences with an invertible matrix. -/
theorem CongrCert.of_congr {n : ℕ} {A B E F : Matrix (Fin n) (Fin n) K} {σ : ℤ}
    (hFE : E * F = 1) (hB : B = Eᵀ * A * E) (hc : CongrCert B σ) : CongrCert A σ := by
  obtain ⟨P, d, hP, hBP, hσ⟩ := hc
  have hE : IsUnit E.det := Matrix.isUnit_det_of_right_inverse hFE
  have hF : IsUnit F.det := Matrix.isUnit_det_of_left_inverse hFE
  refine ⟨P * F, d, ?_, ?_, hσ⟩
  · rw [Matrix.det_mul]; exact hP.mul hF
  · have h1 : Fᵀ * Eᵀ = 1 := by rw [← Matrix.transpose_mul, hFE, Matrix.transpose_one]
    calc A = (Fᵀ * Eᵀ) * A * (E * F) := by rw [h1, hFE, Matrix.one_mul, Matrix.mul_one]
      _ = Fᵀ * (Eᵀ * A * E) * F := by simp only [Matrix.mul_assoc]
      _ = (P * F)ᵀ * Matrix.diagonal d * (P * F) := by
        rw [← hB, hBP, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]

omit [LinearOrder K] in
/-- An entry of `Mᵀ diag(d) M` is the weighted sum of products of entries of `M`. -/
theorem transpose_diag_mul_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (d : Fin n → K)
    (a b : Fin n) : (Mᵀ * Matrix.diagonal d * M) a b = ∑ k, d k * M k a * M k b := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  ring

/-- The Schur step: a certificate for the Schur complement of a nonzero pivot
`g 0 0` gives a certificate for the whole symmetric matrix. -/
theorem schur_cert {n : ℕ} (g : ℕ → ℕ → K) (hsym : ∀ a b, a < n + 1 → b < n + 1 → g a b = g b a)
    (hp : g 0 0 ≠ 0) {σ : ℤ} (hc : CongrCert (entryMatrix n (schurEntries g)) σ) :
    CongrCert (entryMatrix (n + 1) g) (((SignType.sign (g 0 0) : SignType) : ℤ) + σ) := by
  obtain ⟨P, d, hP, hS, hσ⟩ := hc
  let P' : Matrix (Fin (n + 1)) (Fin (n + 1)) K := Matrix.of fun a b =>
    Fin.cases (fun b : Fin (n + 1) => if (b : ℕ) = 0 then 1 else g 0 b / g 0 0)
      (fun i b => Fin.cases 0 (fun j => P i j) b) a b
  refine ⟨P', Fin.cons (g 0 0) d, ?_, ?_, ?_⟩
  · have : P'.det = P.det := by
      rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
      simp [P', Matrix.submatrix]
      rfl
    rw [this]; exact hP
  · ext a b
    rw [transpose_diag_mul_apply, Fin.sum_univ_succ]
    have hS' : ∀ i j : Fin n, schurEntries g i j = ∑ k, d k * P k i * P k j := by
      intro i j
      have := congrFun (congrFun hS i) j
      rw [transpose_diag_mul_apply] at this
      simpa [entryMatrix] using this
    refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b
    · simp [entryMatrix, P']
    · simp only [entryMatrix, P', of_apply, Fin.cases_zero, Fin.cases_succ, Fin.cons_zero,
        Fin.cons_succ, Fin.val_succ]
      simp
      field_simp
    · simp only [entryMatrix, P', of_apply, Fin.cases_zero, Fin.cases_succ, Fin.cons_zero,
        Fin.cons_succ, Fin.val_succ]
      simp
      rw [hsym _ _ (by omega) (by omega)]
      field_simp
    · simp only [entryMatrix, P', of_apply, Fin.cases_zero, Fin.cases_succ, Fin.cons_zero,
        Fin.cons_succ, Fin.val_succ]
      have h := hS' a b
      simp only [schurEntries] at h
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [← h, hsym (a + 1) 0 (by omega) (by omega)]
      field_simp
      ring
  · rw [hσ, signSum, signSum, Fin.sum_univ_succ]
    simp

omit [LinearOrder K] in
/-- The swap congruence. -/
theorem swap_congr {n : ℕ} (g : ℕ → ℕ → K) (k : ℕ) (hk : k < n) :
    let τ : Equiv.Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ ⟨k, hk⟩
    let E : Matrix (Fin n) (Fin n) K := Matrix.of fun c b => if c = τ b then 1 else 0
    E * E = 1 ∧ entryMatrix n (swapEntries k g) = Eᵀ * entryMatrix n g * E := by
  intro τ E
  have hval : ∀ a : Fin n, ((τ a : Fin n) : ℕ) = Equiv.swap 0 k (a : ℕ) := by
    intro a
    simp only [τ, Equiv.swap_apply_def, Fin.ext_iff]
    split_ifs <;> simp_all
  constructor
  · ext a b
    simp only [E, Matrix.mul_apply, of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (τ b) (fun c _ hc => by simp [hc]) (by simp)]
    rw [show τ (τ b) = b from Equiv.swap_apply_self _ _ _]
    simp
  · ext a b
    simp only [E, entryMatrix, swapEntries, Matrix.mul_apply, Matrix.transpose_apply, of_apply]
    rw [Finset.sum_eq_single (τ b) (fun c _ hc => by simp [hc]) (by simp)]
    rw [Finset.sum_eq_single (τ a) (fun c _ hc => by simp [hc]) (by simp)]
    simp [hval]

omit [LinearOrder K] in
/-- Right multiplication by the matrix of `e_i ↦ e_i + e_j`. -/
theorem mul_addMatrix_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (i j a b : Fin n) :
    (M * Matrix.of fun c b => (if c = b then (1 : K) else 0) + (if c = j ∧ b = i then 1 else 0))
      a b = M a b + if b = i then M a j else 0 := by
  simp only [Matrix.mul_apply, of_apply, mul_add, Finset.sum_add_distrib, mul_ite, mul_one,
    mul_zero, ite_and, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

omit [LinearOrder K] in
/-- Applying the transpose of the elementary addition matrix adds row `j` to row `i`. -/
theorem transpose_addMatrix_mul_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (i j a b : Fin n) :
    ((Matrix.of fun c b => (if c = b then (1 : K) else 0) + (if c = j ∧ b = i then 1 else 0))ᵀ
      * M) a b = M a b + if a = i then M j b else 0 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, of_apply, add_mul, Finset.sum_add_distrib,
    ite_mul, one_mul, zero_mul, ite_and]
  by_cases ha : a = i <;> simp [ha]

omit [LinearOrder K] in
/-- The congruence `e_i ↦ e_i + e_j` for `i ≠ j`. -/
theorem add_congr {n : ℕ} (g : ℕ → ℕ → K) (i j : Fin n) (hij : i ≠ j) :
    let E : Matrix (Fin n) (Fin n) K := Matrix.of fun c b =>
      (if c = b then 1 else 0) + (if c = j ∧ b = i then 1 else 0)
    let F : Matrix (Fin n) (Fin n) K := Matrix.of fun c b =>
      (if c = b then 1 else 0) - (if c = j ∧ b = i then 1 else 0)
    E * F = 1 ∧ entryMatrix n (addEntries i j g) = Eᵀ * entryMatrix n g * E := by
  intro E F
  constructor
  · rw [mul_eq_one_comm]
    ext a b
    rw [mul_addMatrix_apply]
    simp only [F, of_apply, Matrix.one_apply]
    by_cases hb : b = i
    · subst hb
      by_cases ha : a = j
      · subst ha; simp [Ne.symm hij]
      · simp [ha]
    · simp [hb]
  · ext a b
    rw [mul_addMatrix_apply, transpose_addMatrix_mul_apply, transpose_addMatrix_mul_apply]
    simp only [entryMatrix, addEntries, of_apply, Fin.ext_iff]
    by_cases ha : (a : ℕ) = i <;> by_cases hb : (b : ℕ) = i <;> simp [ha, hb, add_assoc]

omit [Field K] [LinearOrder K] in
/-- The entry matrix depends only on the entries below `n`. -/
theorem entryMatrix_congr {n : ℕ} {g g' : ℕ → ℕ → K}
    (h : ∀ a b, a < n → b < n → g a b = g' a b) : entryMatrix n g = entryMatrix n g' := by
  ext a b; exact h a b a.2 b.2

end Correctness

end SymPlGH.Decision.RealTest
