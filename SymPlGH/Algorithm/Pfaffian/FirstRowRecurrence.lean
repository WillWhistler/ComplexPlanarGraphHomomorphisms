module

public import SymPlGH.Algorithm.Pfaffian.GeneralRowAddition

/-!
# First-row recurrence for skew Pfaffians

The first row is decomposed into coordinate rows. Pfaffian linearity
reduces the result to one chosen partner at a time; moving that partner
to position one permits the isolated-pair theorem. The remaining
matrix retains the physical order after that swap, and the permutation
sign is kept in the formula.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian
noncomputable section
open Finset
open scoped Classical

private def firstRowBasis {K : Type} [Zero K] [One K] {m : ℕ}
    (j : Fin (2 * m + 1)) : Fin (2 * (m + 1)) → K :=
  fun i => if i = j.succ then 1 else 0

private theorem firstRowBasis_zero {K : Type} [Zero K] [One K] {m : ℕ}
    (j : Fin (2 * m + 1)) : firstRowBasis (K := K) j 0 = 0 := by
  have h : (0 : Fin (2 * (m + 1))) ≠ j.succ :=
    Ne.symm (Fin.succ_ne_zero j)
  simp [firstRowBasis, h]

private theorem firstRow_reconstruct
    {K : Type} [Field K] [CharZero K] {m : ℕ}
    (M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)
    (hM : ∀ i j, M j i = -M i j) :
    (fun i => M 0 i) =
      ∑ j : Fin (2 * m + 1), M 0 j.succ • (firstRowBasis (K := K) j) := by
  funext i
  cases i using Fin.cases with
  | zero =>
      simp [firstRowBasis_zero, skew_diagonal_zero M hM 0]
  | succ k =>
      simp [firstRowBasis, Pi.smul_apply, smul_eq_mul]

private theorem pfaffian_replaceFirst_zero
    {K : Type} [Field K] {m : ℕ}
    (M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)
    (hM : ∀ i j, M j i = -M i j) :
    pfaffian (replaceFirst M 0) = 0 := by
  have h := pfaffian_replaceFirst_smul M hM (0 : Fin (2 * (m + 1)) → K)
    (by simp) (0 : K)
  simpa using h

private theorem pfaffian_replaceFirst_sum
    {K : Type} [Field K] {m : ℕ} {ι : Type} [DecidableEq ι]
    (M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)
    (hM : ∀ i j, M j i = -M i j)
    (s : Finset ι)
    (v : ι → Fin (2 * (m + 1)) → K)
    (hv : ∀ i ∈ s, v i 0 = 0) :
    pfaffian (replaceFirst M (∑ i ∈ s, v i)) =
      ∑ i ∈ s, pfaffian (replaceFirst M (v i)) := by
  induction s using Finset.induction_on with
  | empty =>
      simpa using pfaffian_replaceFirst_zero M hM
  | @insert a s ha ih =>
      have hva : v a 0 = 0 := hv a (Finset.mem_insert_self _ _)
      have hvs : ∀ i ∈ s, v i 0 = 0 := by
        intro i hi
        exact hv i (Finset.mem_insert_of_mem hi)
      have hs0 : (∑ i ∈ s, v i) 0 = 0 := by
        simp only [Finset.sum_apply]
        exact Finset.sum_eq_zero (fun i hi => hvs i hi)
      simp only [Finset.sum_insert ha]
      rw [pfaffian_replaceFirst_add M hM (v a) (∑ i ∈ s, v i)
        hva hs0]
      rw [ih hvs]

private theorem pfaffian_eq_firstRowBasisSum
    {K : Type} [Field K] [CharZero K] {m : ℕ}
    (M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)
    (hM : ∀ i j, M j i = -M i j) :
    pfaffian M =
      ∑ j : Fin (2 * m + 1),
        M 0 j.succ * pfaffian (replaceFirst M ((firstRowBasis (K := K) j))) := by
  have hMreplace : replaceFirst M (fun i => M 0 i) = M := by
    funext i j
    by_cases hi : i = 0
    · subst i
      simp
    · by_cases hj : j = 0
      · subst j
        simp only [replaceFirst, ite_eq_right hi, ite_true]
        exact (hM 0 i).symm
      · simp [replaceFirst, hi, hj]
  calc
    pfaffian M = pfaffian (replaceFirst M (fun i => M 0 i)) :=
      congrArg pfaffian hMreplace.symm
    _ = pfaffian (replaceFirst M
          (∑ j : Fin (2 * m + 1), M 0 j.succ • (firstRowBasis (K := K) j))) := by
      exact congrArg (fun v => pfaffian (replaceFirst M v))
        (firstRow_reconstruct M hM)
    _ = ∑ j : Fin (2 * m + 1),
          M 0 j.succ * pfaffian (replaceFirst M ((firstRowBasis (K := K) j))) := by
      have hv (j : Fin (2 * m + 1)) :
          (M 0 j.succ • (firstRowBasis (K := K) j)) 0 = 0 := by
        simp [firstRowBasis_zero]
      rw [pfaffian_replaceFirst_sum M hM Finset.univ
        (fun j : Fin (2 * m + 1) => M 0 j.succ • (firstRowBasis (K := K) j))
        (by intro j _; exact hv j)]
      simp_rw [pfaffian_replaceFirst_smul M hM ((firstRowBasis (K := K) _))
        (firstRowBasis_zero _)]

/-- Swap the chosen first-row partner into position one. -/
def firstRowPartnerSwap {m : ℕ}
    (j : Fin (2 * m + 1)) :
    Equiv.Perm (Fin (2 * (m + 1))) :=
  Equiv.swap 1 j.succ

private theorem firstRowPartnerSwap_zero {m : ℕ}
    (j : Fin (2 * m + 1)) : firstRowPartnerSwap j 0 = 0 := by
  have h01 : (0 : Fin (2 * (m + 1))) ≠ 1 := Fin.zero_ne_one
  have h0j : (0 : Fin (2 * (m + 1))) ≠ j.succ :=
    Ne.symm (Fin.succ_ne_zero j)
  exact Equiv.swap_apply_of_ne_of_ne h01 h0j

private theorem firstRowPartnerSwap_one {m : ℕ}
    (j : Fin (2 * m + 1)) : firstRowPartnerSwap j 1 = j.succ := by
  simp [firstRowPartnerSwap]

/-- The residual matrix on positions two onward after the partner swap. -/
def firstRowSwapMinor {K : Type} {m : ℕ}
    (M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)
    (j : Fin (2 * m + 1)) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) K :=
  fun a b => M (firstRowPartnerSwap j a.succ.succ)
    (firstRowPartnerSwap j b.succ.succ)

private theorem pfaffian_firstRowBasis_eq_swapMinor
    {K : Type} [Field K] [CharZero K] {m : ℕ}
    (M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)
    (hM : ∀ i j, M j i = -M i j)
    (j : Fin (2 * m + 1)) :
    pfaffian (replaceFirst M (firstRowBasis (K := K) j)) =
      ((Equiv.Perm.sign (firstRowPartnerSwap j) : ℤ) : K) *
        pfaffian (firstRowSwapMinor M j) := by
  let X := replaceFirst M (firstRowBasis (K := K) j)
  let τ := firstRowPartnerSwap j
  have hX : ∀ a b, X b a = -X a b :=
    replaceFirst_skew M hM _ (firstRowBasis_zero j)
  have hτ0 : τ 0 = 0 := firstRowPartnerSwap_zero j
  have hτ1 : τ 1 = j.succ := firstRowPartnerSwap_one j
  have hzero : ∀ k, k ≠ 1 → relabel X τ 0 k = 0 := by
    intro k hk
    have hnot : τ k ≠ j.succ := by
      intro h
      apply hk
      apply τ.injective
      exact h.trans hτ1.symm
    change X (τ 0) (τ k) = 0
    rw [hτ0]
    change firstRowBasis (K := K) j (τ k) = 0
    simp [firstRowBasis, hnot]
  have hfirst : relabel X τ 0 1 = 1 := by
    change X (τ 0) (τ 1) = 1
    rw [hτ0, hτ1]
    change firstRowBasis (K := K) j j.succ = 1
    simp [firstRowBasis]
  have htail (a b : Fin (2 * m)) :
      relabel X τ a.succ.succ b.succ.succ =
        firstRowSwapMinor M j a b := by
    have ha : τ a.succ.succ ≠ 0 := by
      intro heq
      have heq' : τ a.succ.succ = τ 0 := heq.trans hτ0.symm
      exact (Fin.succ_ne_zero a.succ) (τ.injective heq')
    have hb : τ b.succ.succ ≠ 0 := by
      intro heq
      have heq' : τ b.succ.succ = τ 0 := heq.trans hτ0.symm
      exact (Fin.succ_ne_zero b.succ) (τ.injective heq')
    change X (τ a.succ.succ) (τ b.succ.succ) =
      M (τ a.succ.succ) (τ b.succ.succ)
    simp [X, replaceFirst, ha, hb]
  have hpf := pfaffian_isolated (relabel X τ)
    (relabel_skew X hX τ) hzero
  rw [hfirst] at hpf
  simp only [one_mul] at hpf
  have hminor :
      (fun a b : Fin (2 * m) =>
        relabel X τ a.succ.succ b.succ.succ) = firstRowSwapMinor M j := by
    funext a b
    exact htail a b
  rw [hminor] at hpf
  calc
    pfaffian X = ((Equiv.Perm.sign τ : ℤ) : K) *
        pfaffian (relabel X τ) :=
      pfaffian_eq_sign_mul_relabel X τ
    _ = ((Equiv.Perm.sign τ : ℤ) : K) *
        pfaffian (firstRowSwapMinor M j) := by rw [hpf]

/-- Expand a skew Pfaffian along the first row. Each partner is swapped
into position one; the tail minor retains the resulting order. -/
theorem pfaffian_firstRow_eq_swapMinor
    {K : Type} [Field K] [CharZero K] {m : ℕ}
    (M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)
    (hM : ∀ i j, M j i = -M i j) :
    pfaffian M =
      ∑ j : Fin (2 * m + 1),
        M 0 j.succ *
          ((Equiv.Perm.sign (firstRowPartnerSwap j) : ℤ) : K) *
            pfaffian (firstRowSwapMinor M j) := by
  rw [pfaffian_eq_firstRowBasisSum M hM]
  apply Finset.sum_congr rfl
  intro j _
  rw [pfaffian_firstRowBasis_eq_swapMinor M hM j]
  ring

end
end SymPlGH.Algorithm.Pfaffian
