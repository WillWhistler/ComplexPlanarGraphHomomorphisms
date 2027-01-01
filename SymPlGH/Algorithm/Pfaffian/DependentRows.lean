module

public import SymPlGH.Algorithm.Pfaffian.GeneralRowAddition
public import SymPlGH.Algorithm.Pfaffian.BlockDiagonalProduct

/-!
# Pfaffian vanishing under a row dependence

The Pfaffian is linear in one row together with its matching column.
If that row lies in the span of the others, alternatingness makes the
Pfaffian zero. The statement uses an explicit finite row equation.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

noncomputable section

private theorem replaceFirst_original
    {K : Type*} [Field K] {m : ℕ}
    (M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)
    (hM : ∀ i j, M j i = -M i j) :
    replaceFirst M (fun j => M 0 j) = M := by
  funext i j
  by_cases hi : i = 0
  · subst i
    simp [replaceFirst]
  · by_cases hj : j = 0
    · subst j
      simp [replaceFirst, hi, hM 0 i]
    · simp [replaceFirst, hi, hj]

private theorem pfaffian_replaceFirst_zero
    {K : Type*} [Field K] {m : ℕ}
    (M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)
    (hM : ∀ i j, M j i = -M i j) :
    pfaffian (replaceFirst M (0 : Fin (2 * (m + 1)) → K)) = 0 := by
  have h := pfaffian_replaceFirst_smul M hM
    (0 : Fin (2 * (m + 1)) → K) (by simp) (0 : K)
  simpa using h

/-- Finite additivity of the Pfaffian in the distinguished first row. -/
theorem pfaffian_replaceFirst_sum
    {K : Type*} [Field K] {m : ℕ} {α : Type*}
    (M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)
    (hM : ∀ i j, M j i = -M i j)
    (s : Finset α) (v : α → Fin (2 * (m + 1)) → K)
    (hv : ∀ a ∈ s, v a 0 = 0) :
    pfaffian (replaceFirst M (∑ a ∈ s, v a)) =
      ∑ a ∈ s, pfaffian (replaceFirst M (v a)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact pfaffian_replaceFirst_zero M hM
  | @insert a s ha ih =>
      have hvs : ∀ b ∈ s, v b 0 = 0 := by
        intro b hb
        exact hv b (Finset.mem_insert_of_mem hb)
      have hsum0 : (∑ b ∈ s, v b) 0 = 0 := by
        rw [Finset.sum_apply]
        exact Finset.sum_eq_zero (fun b hb => hvs b hb)
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      rw [pfaffian_replaceFirst_add M hM
        (v a) (∑ b ∈ s, v b)
        (hv a (Finset.mem_insert_self a s)) hsum0]
      rw [ih hvs]

/-- A first row explicitly in the span of the other rows forces
the Pfaffian to vanish. -/
theorem pfaffian_zero_of_firstRow_combination
    {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)
    (hM : ∀ i j, M j i = -M i j)
    (coeff : Fin (2 * (m + 1)) → K)
    (hcoeff : coeff 0 = 0)
    (hrow : ∀ j, M 0 j =
      ∑ i : Fin (2 * (m + 1)), coeff i * M i j) :
    pfaffian M = 0 := by
  let v : Fin (2 * (m + 1)) → Fin (2 * (m + 1)) → K :=
    fun i j => if j = 0 then 0 else coeff i * M i j
  have hv0 (i : Fin (2 * (m + 1))) : v i 0 = 0 := by simp [v]
  have hsum : (∑ i : Fin (2 * (m + 1)), v i) =
      (fun j => M 0 j) := by
    funext j
    by_cases hj : j = 0
    · subst j
      simp [v, skew_diagonal_zero M hM 0]
    · simpa [v, hj] using (hrow j).symm
  have hterm (i : Fin (2 * (m + 1))) :
      pfaffian (replaceFirst M (v i)) = 0 := by
    by_cases hi : i = 0
    · subst i
      have hvzero : v 0 = 0 := by
        funext j
        simp [v, hcoeff]
      rw [hvzero]
      exact pfaffian_replaceFirst_zero M hM
    · have hvec : v i = coeff i •
          (fun j => if j = 0 then 0 else M i j) := by
        funext j
        by_cases hj : j = 0 <;> simp [v, hj, Pi.smul_apply, smul_eq_mul]
      rw [hvec, pfaffian_replaceFirst_smul M hM _ (by simp)]
      exact mul_eq_zero.mpr (Or.inr
        (pfaffian_replaceFirst_otherRow M hM i hi))
  calc
    pfaffian M = pfaffian (replaceFirst M (fun j => M 0 j)) :=
      congrArg pfaffian (replaceFirst_original M hM).symm
    _ = pfaffian (replaceFirst M (∑ i, v i)) := by
      rw [hsum]
      rfl
    _ = ∑ i, pfaffian (replaceFirst M (v i)) :=
      pfaffian_replaceFirst_sum M hM Finset.univ v
        (by intro a _; exact hv0 a)
    _ = 0 := Finset.sum_eq_zero (fun i _ => hterm i)

/-- An explicitly dependent row at any index forces the Pfaffian to
vanish. The coefficient of that row is zero in the displayed span. -/
theorem pfaffian_zero_of_row_combination
    {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)
    (hM : ∀ i j, M j i = -M i j)
    (target : Fin (2 * (m + 1)))
    (coeff : Fin (2 * (m + 1)) → K)
    (hcoeff : coeff target = 0)
    (hrow : ∀ j, M target j =
      ∑ i : Fin (2 * (m + 1)), coeff i * M i j) :
    pfaffian M = 0 := by
  let σ := Equiv.swap (0 : Fin (2 * (m + 1))) target
  let N := relabel M σ
  let coeff' : Fin (2 * (m + 1)) → K := fun i => coeff (σ i)
  have hσ0 : σ 0 = target := by simp [σ]
  have hN : ∀ i j, N j i = -N i j := relabel_skew M hM σ
  have hcoeff' : coeff' 0 = 0 := by simpa [coeff', hσ0] using hcoeff
  have hrow' (j : Fin (2 * (m + 1))) :
      N 0 j = ∑ i, coeff' i * N i j := by
    calc
      N 0 j = ∑ i, coeff i * M i (σ j) := by
        simpa [N, relabel, hσ0] using hrow (σ j)
      _ = ∑ i, coeff (σ i) * M (σ i) (σ j) :=
        (Equiv.sum_comp σ (fun i => coeff i * M i (σ j))).symm
      _ = ∑ i, coeff' i * N i j := rfl
  have hzero : pfaffian N = 0 :=
    pfaffian_zero_of_firstRow_combination N hN coeff' hcoeff' hrow'
  rw [pfaffian_eq_sign_mul_relabel M σ, hzero, mul_zero]

/-- The explicit row-dependence criterion at any even matrix size. -/
theorem pfaffian_zero_of_row_combination_even
    {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K)
    (hM : ∀ i j, M j i = -M i j)
    (heven : n % 2 = 0)
    (target : Fin n) (coeff : Fin n → K)
    (hcoeff : coeff target = 0)
    (hrow : ∀ j, M target j = ∑ i, coeff i * M i j) :
    pfaffian M = 0 := by
  by_cases hn : n = 0
  · subst n
    exact target.elim0
  · let m := n / 2 - 1
    have hsize : n = 2 * (m + 1) := by omega
    let e : Fin (2 * (m + 1)) ≃ Fin n :=
      (Fin.castOrderIso hsize.symm).toEquiv
    let N : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K :=
      fun i j => M (e i) (e j)
    let target' : Fin (2 * (m + 1)) := Fin.cast hsize target
    let coeff' : Fin (2 * (m + 1)) → K := fun i => coeff (e i)
    have hN : ∀ i j, N j i = -N i j := by
      intro i j
      exact hM _ _
    have htarget : e target' = target := by simp [e, target']
    have hcoeff' : coeff' target' = 0 := by
      simpa [coeff', htarget] using hcoeff
    have hrow' (j : Fin (2 * (m + 1))) :
        N target' j = ∑ i, coeff' i * N i j := by
      calc
        N target' j = ∑ i : Fin n, coeff i * M i (e j) := by
          simpa [N, htarget] using hrow (e j)
        _ = ∑ i : Fin (2 * (m + 1)),
            coeff (e i) * M (e i) (e j) :=
          (Equiv.sum_comp e (fun i => coeff i * M i (e j))).symm
        _ = ∑ i, coeff' i * N i j := rfl
    have hzero : pfaffian N = 0 :=
      pfaffian_zero_of_row_combination N hN target' coeff' hcoeff' hrow'
    have hcast : N = fun i j =>
        M (Fin.cast hsize.symm i) (Fin.cast hsize.symm j) := by
      funext i j
      rfl
    rw [hcast] at hzero
    exact (pfaffian_fin_cast hsize M).symm.trans hzero

end

end SymPlGH.Algorithm.Pfaffian
