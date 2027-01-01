module

public import SymPlGH.Paper.Section44PrintedCutoff

/-!
# The period of Section 44.1 and the integers of the construction (Table 45.bounds, rows 17, 19)

The construction runs at the tag period `h = 2^{t+1}` and the leaf bound `6 · 2^t` of the candidate
of exponent `t`; Section 44.1 takes the period `δ = 2^t`, doubled when it is two. At `δ = 2^t`
(`t ≠ 1`) the period is `h = 2δ` and the integers agree with the printed ones; at `t = 1` the printed
period is `δ = 4 = h`, and the integers of the construction are at most the printed ones, since
`φ(4) = 2 ≤ φ(8) = 4`.

* `printedPeriodOf`: the period of Section 44.1 at the exponent `t`;
* `oddTableN_le_nRep`: the tuple bound of the construction is at most `n_rep`;
* `three_oddTableU_le_lPre`: `3u ≤ ℓ_pre` at half the leaf bound;
* `printedCutoff_le_lCut`: the cutoff of the construction is at most the printed `ℓ_cut`, with
  equality for `t ≠ 1` (`printedCutoff_eq_lCut`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open SymPlGH.Paper.PrintedRows

/-- The period of Section 44.1 at the exponent `t`: `2^t`, doubled when it is two. -/
def printedPeriodOf (t : ℕ) : ℕ := if 2 ^ t = 2 then 4 else 2 ^ t

theorem printedPeriod_eq (w : SymPlGH.Decision.Branch.PrimCert) : printedPeriod w = printedPeriodOf w.t := rfl

theorem two_pow_eq_two_iff (t : ℕ) : 2 ^ t = 2 ↔ t = 1 := by
  constructor
  · intro h
    exact Nat.pow_right_injective (le_refl 2) (h.trans (pow_one 2).symm)
  · rintro rfl
    rfl

/-- **At `t ≠ 1` the tag period is twice the printed period.** -/
theorem period_eq_two_mul {t : ℕ} (ht : t ≠ 1) : 2 ^ (t + 1) = 2 * printedPeriodOf t := by
  have hn : ¬ 2 ^ t = 2 := fun h => ht ((two_pow_eq_two_iff t).1 h)
  simp only [printedPeriodOf, hn, ↓reduceIte, pow_succ]
  ring

/-- **The tuple bound of the construction is at most `n_rep`** at the printed period. -/
theorem oddTableN_le_nRep (n t : ℕ) :
    oddTableN (oddTableQ n (2 ^ (t + 1))) (2 ^ (t + 1)) ≤ nRep n (printedPeriodOf t) := by
  by_cases ht : t = 1
  · subst ht
    have e : printedPeriodOf 1 = 4 := rfl
    rw [e]
    simp only [oddTableN, nRep, factF_eq, phiC_eq]
    have h4 : Nat.totient (2 ^ (1 + 1)) ≤ Nat.totient (2 * 4) := by decide
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h4)))
  · rw [period_eq_two_mul ht, oddTableN_candidate]

/-- **`3u ≤ ℓ_pre`** at half the leaf bound `3 · 2^t` and the printed period. -/
theorem three_oddTableU_le_lPre (n t : ℕ) :
    3 * oddTableU (oddTableQ n (2 ^ (t + 1))) (2 ^ (t + 1)) (3 * 2 ^ t) ≤ lPre n (printedPeriodOf t) := by
  by_cases ht : t = 1
  · subst ht
    have e : printedPeriodOf 1 = 4 := rfl
    have h := oddTableN_le_nRep n 1
    rw [e] at h ⊢
    have h2 := Nat.pow_le_pow_right (show 0 < 2 by norm_num) h
    show 3 * (2 ^ oddTableN (oddTableQ n (2 ^ (1 + 1))) (2 ^ (1 + 1)) * (3 * 2 ^ 1)) ≤ 9 * 4 * 2 ^ nRep n 4
    omega
  · have e1 : 3 * 2 ^ t = 3 * printedPeriodOf t := by
      have hn : ¬ 2 ^ t = 2 := fun h => ht ((two_pow_eq_two_iff t).1 h)
      simp only [printedPeriodOf, hn, ↓reduceIte]
    rw [e1, period_eq_two_mul ht, three_oddTableU_candidate]

/-- **The cutoff of the construction is at most the printed `ℓ_cut`** (row 19). -/
theorem printedCutoff_le_lCut (n t : ℕ) :
    printedCutoff (oddTableU (oddTableQ n (2 ^ (t + 1))) (2 ^ (t + 1)) (3 * 2 ^ t))
      (oddTableK (oddTableQ n (2 ^ (t + 1)))) ≤ lCut n (printedPeriodOf t) := by
  have h := three_oddTableU_le_lPre n t
  exact max_le_max le_rfl (Nat.mul_le_mul (by omega) le_rfl)

/-- **The cutoff of the construction is the printed `ℓ_cut`** at `t ≠ 1`. -/
theorem printedCutoff_eq_lCut {n t : ℕ} (ht : t ≠ 1) :
    printedCutoff (oddTableU (oddTableQ n (2 ^ (t + 1))) (2 ^ (t + 1)) (3 * 2 ^ t))
      (oddTableK (oddTableQ n (2 ^ (t + 1)))) = lCut n (printedPeriodOf t) := by
  have e1 : 3 * 2 ^ t = 3 * printedPeriodOf t := by
    have hn : ¬ 2 ^ t = 2 := fun h => ht ((two_pow_eq_two_iff t).1 h)
    simp only [printedPeriodOf, hn, ↓reduceIte]
  rw [e1, period_eq_two_mul ht, printedCutoff_candidate]

end SymPlGH.Decision.Compile.Bal.OddCol
