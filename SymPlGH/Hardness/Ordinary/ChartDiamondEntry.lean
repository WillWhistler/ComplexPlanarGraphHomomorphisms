module

public import SymPlGH.Hardness.Ordinary.DiamondPump

/-!
# Twins of a positive semidefinite matrix with constant diagonal

See Section 35.

* `psd_entry_eq_diag_iff`: for a real positive semidefinite matrix with
  constant diagonal `σ`, an entry equals `σ` exactly when the two rows are
  equal.
* `realDiam_entry_iff_rows`: the diamond `Δ(X)` of a nonnegative matrix is
  such a matrix, so its twin relation in row form and in entry form agree.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open scoped BigOperators Matrix ComplexConjugate

variable {n : Type} [Fintype n] [DecidableEq n]

/-- **Twins at constant diagonal**: in a real positive semidefinite matrix
with constant diagonal `σ`, `M a b = σ` exactly when the rows of `a` and `b`
are equal. -/
theorem psd_entry_eq_diag_iff {M : Matrix n n ℝ} (hM : M.PosSemidef) {σ : ℝ}
    (hd : ∀ a, M a a = σ) (a b : n) : M a b = σ ↔ M a = M b := by
  constructor
  · intro hab
    let x : n → ℝ := Pi.single a 1 - Pi.single b 1
    have hmv : ∀ c, (M *ᵥ x) c = M c a - M c b := by
      intro c
      simp [x, Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib, Pi.single_apply]
    have hq : star x ⬝ᵥ (M *ᵥ x) = 0 := by
      have hba : M b a = M a b := psd_symm hM a b
      simp only [star_trivial, dotProduct, hmv]
      simp [x, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, hd, hab, hba]
    have hz := (hM.dotProduct_mulVec_zero_iff (x := x)).mp hq
    funext c
    have hc := congrFun hz c
    rw [hmv] at hc
    rw [← psd_symm hM a c, ← psd_symm hM b c]
    simp only [Pi.zero_apply] at hc
    linarith
  · intro h
    rw [h]
    exact hd b

variable (H : Matrix n n ℂ)

/-- **The twin relation of the diamond** in entry form and in row form. -/
theorem realDiam_entry_iff_rows (hu : Unimodular H) {X : Matrix n n ℝ} (nn : ∀ a b, 0 ≤ X a b)
    (u v : n) : realDiam H X u v = realDiam H X u u ↔ realDiam H X u = realDiam H X v :=
  psd_entry_eq_diag_iff (diam_posSemidef nn)
    (fun a => (diam_diag hu X a).trans (diam_diag hu X u).symm) u v

end SymPlGH.Hardness.Ordinary
