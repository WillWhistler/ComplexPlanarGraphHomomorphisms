module

public import SymPlGH.Algorithm.Pfaffian.FinitePivotSearch

/-!
# Finite-scan Pfaffian elimination

The elimination uses a concrete finite pivot scan and field operations. For a
field with decidable equality it is a Lean function, and its result is
proved equal to the permutation-sum Pfaffian. Its TM2 cost over
encoded number-field coordinates is a separate statement.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

/-- Recursive Pfaffian elimination with a finite list scan for each pivot. -/
def finiteEliminationValue {K : Type*} [Field K] [DecidableEq K] :
    (m : ℕ) → Matrix (Fin (2 * m)) (Fin (2 * m)) K → K
  | 0, _ => 1
  | m + 1, M =>
      match firstNonzeroPivot M with
      | none => 0
      | some pivot =>
          let σ := Equiv.swap (1 : Fin (2 * (m + 1))) pivot
          let N := relabel M σ
          (Equiv.Perm.sign σ : ℤ) *
            (N 0 1 * finiteEliminationValue m
              (fun i j : Fin (2 * m) =>
                pivotClear N i.succ.succ j.succ.succ))

/-- Finite-scan pivot elimination computes the Pfaffian of a skew-symmetric matrix. -/
theorem finiteEliminationValue_eq_pfaffian
    {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    (m : ℕ) (M : Matrix (Fin (2 * m)) (Fin (2 * m)) K)
    (hM : ∀ i j, M j i = -M i j) :
    finiteEliminationValue m M = pfaffian M := by
  induction m with
  | zero => simp [finiteEliminationValue, pfaffian]
  | succ m ih =>
      unfold finiteEliminationValue
      cases hsearch : firstNonzeroPivot M with
      | none =>
          have hrow : ∀ j : Fin (2 * (m + 1)), j ≠ 1 → M 0 j = 0 := by
            intro j hj
            by_cases hj0 : j = 0
            · subst j
              exact skew_diagonal_zero M hM 0
            · exact firstNonzeroPivot_none M hsearch j hj0
          have hpivot : M 0 1 = 0 :=
            firstNonzeroPivot_none M hsearch 1 (by simp)
          have hzero := pfaffian_isolated M hM hrow
          rw [hpivot] at hzero
          simp at hzero
          simpa only [hsearch] using hzero.symm
      | some pivot =>
          let σ := Equiv.swap (1 : Fin (2 * (m + 1))) pivot
          let N := relabel M σ
          have hpivot0 : pivot ≠ 0 := (firstNonzeroPivot_some M pivot hsearch).1
          have hpivotNZ : M 0 pivot ≠ 0 :=
            (firstNonzeroPivot_some M pivot hsearch).2
          have hσzero : σ 0 = 0 := by
            change Equiv.swap (1 : Fin (2 * (m + 1))) pivot 0 = 0
            exact Equiv.swap_apply_of_ne_of_ne (by simp) hpivot0.symm
          have hσone : σ 1 = pivot := by simp [σ]
          have hN : ∀ i j, N j i = -N i j := relabel_skew M hM σ
          have hNpivot : N 0 1 ≠ 0 := by
            simpa only [N, relabel, hσzero, hσone] using hpivotNZ
          have hminor : ∀ i j : Fin (2 * m),
              pivotClear N j.succ.succ i.succ.succ =
                -pivotClear N i.succ.succ j.succ.succ := by
            intro i j
            exact pivotClear_skew N hN i.succ.succ j.succ.succ
          change (Equiv.Perm.sign σ : ℤ) *
            (N 0 1 * finiteEliminationValue m
              (fun i j : Fin (2 * m) =>
                pivotClear N i.succ.succ j.succ.succ)) = pfaffian M
          rw [ih _ hminor]
          rw [← pfaffian_pivot_recurrence N hN hNpivot]
          exact (pfaffian_eq_sign_mul_relabel M σ).symm

end SymPlGH.Algorithm.Pfaffian
