module

public import SymPlGH.Evaluation.Odd.Codes.FrobPassedReader
public import SymPlGH.Core.ProbeHalfBraidRestriction

/-!
# The junction cut against the passed partition: the twisted relation of the half-braid (Section 15)

Lemma 15.17 (the reference points cross every code literally), Section 15 and Lemma 15.17 (the code
brought past `Wᵛ` by its half-passage).

Let `R` be the passage of an outer code through the first letter (blocks `B_(u p)`), `S` the half-passage of the code
through it, and `C` their mixed crossing, with the half-braid `ProbeHalfBraid C R S`. When the reference point `t₀`
crosses literally (`C (v, t₀) = e_(t₀, v)`), the junction cut `B_(t₀ c)` meets a block of `S` by the crossing:
`B_(t₀ c) S_(y x) = Σ_(x', c') C_((x', c'), (c, x)) S_(y x') B_(t₀ c')` (`refRow_mul_half`). For the passed partition
`Θ_x = Σ_l Q_l (S_(ι l, x) ⊗ 1)` with middle actions commuting with the cut,
`(B_(t₀ c) ⊗ 1) Θ_x = Σ_(x', c') C_((x', c'), (c, x)) Θ_(x') (B_(t₀ c') ⊗ 1)` (`refRowCut_mul_passedPartition`). If the
crossing is literal at every pin as well, the cut commutes with every `Θ_x` (`refRowCut_comm_passedPartition`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

variable {P Q Y₁ Y₂ Λ : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] [Fintype Y₁] [DecidableEq Y₁]
  [Fintype Y₂] [DecidableEq Y₂] [Fintype Λ]
  {C : Matrix (Q × P) (P × Q) ℂ} {R : Matrix (Y₁ × P) (P × Y₁) ℂ} {S : Matrix (Y₁ × Q) (Q × Y₁) ℂ}

/-- **The twisted relation of the half-braid at the reference row.** -/
theorem refRow_mul_half (hC : ProbeHalfBraid C R S) (t₀ : P)
    (hlit : ∀ v (i : P × Q), C (v, t₀) i = if i = (t₀, v) then 1 else 0) (c : P) (y x : Q) :
    passageBlock R t₀ c * passageBlock S y x =
      ∑ j : Q × P, C j (c, x) • (passageBlock S y j.1 * passageBlock R t₀ j.2) := by
  rw [← hC c t₀ x y]
  simp only [hlit, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_ite_eq' Finset.univ (t₀, y)]
  simp

/-- **The junction cut against the passed partition** (for Lemma 15.17). -/
theorem refRowCut_mul_passedPartition (hC : ProbeHalfBraid C R S) (t₀ : P)
    (hlit : ∀ v (i : P × Q), C (v, t₀) i = if i = (t₀, v) then 1 else 0) (ι : Λ → Q)
    (Qm : Λ → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ)
    (hQ : ∀ c l, (passageBlock R t₀ c ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) * Qm l = Qm l * (passageBlock R t₀ c ⊗ₖ 1))
    (c : P) (x : Q) :
    (passageBlock R t₀ c ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) * refPassedPartition S ι Qm x =
      ∑ j : Q × P, C j (c, x) • (refPassedPartition S ι Qm j.1 * (passageBlock R t₀ j.2 ⊗ₖ 1)) := by
  unfold refPassedPartition
  simp only [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hk : (∑ j : Q × P, C j (c, x) • (passageBlock S (ι l) j.1 * passageBlock R t₀ j.2)) ⊗ₖ
      (1 : Matrix Y₂ Y₂ ℂ) = ∑ j : Q × P, C j (c, x) •
        ((passageBlock S (ι l) j.1 * passageBlock R t₀ j.2) ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) := by
    ext p q
    simp [Matrix.sum_apply, Finset.sum_mul, mul_assoc]
  rw [← Matrix.mul_assoc, hQ c l, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul,
    refRow_mul_half hC t₀ hlit c (ι l) x, hk, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_smul, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one]

end SymPlGH.Evaluation.Odd.Codes
