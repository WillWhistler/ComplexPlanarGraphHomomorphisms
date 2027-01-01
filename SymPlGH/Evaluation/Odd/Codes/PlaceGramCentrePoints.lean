module

public import SymPlGH.Evaluation.Odd.Codes.FrobCodeBlockUnits

/-!
# The points of the centre under its relative unit (Lemma 15.17)

Lemma 15.17 (the block units of a special algebra), Lemma 15.17 (the relative unit of the centre at the copied pin).

For matrix units of a code `Z` with central block units `z_a` (`FrobCode.blockUnit`) and an idempotent `e` of its range
with `e η = e`, the vectors `w_a = e z_a` (`relPoints`) are orthogonal idempotents under `e` and sum to `e`
(`relPoints_orth`, `relPoints_under`, `relPoints_sum`), given the associativity of the product. For the commutative
centre the `z_a` are its points, so the `w_a` are the points of the centre under the relative unit: the centre data of
`CentreCounted` at the copied pin.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition

namespace FrobCode

variable {K : FrobCode} (MU : EmbeddedRegularMatrixUnits (algebraMap ℂ ℂ) K.P K.m K.η)

/-- The vector multiplication by zero is zero. -/
theorem vmul_zero_right' (x : K.H → ℂ) : K.vmul x 0 = 0 := by
  funext g
  simp [vmul]

/-- The vector multiplication of a code is additive in its second argument. -/
theorem vmul_sum_right' {ι : Type} [Fintype ι] (x : K.H → ℂ) (f : ι → K.H → ℂ) :
    K.vmul x (∑ i, f i) = ∑ i, K.vmul x (f i) := by
  funext g
  simp only [vmul, Finset.sum_apply, Finset.mul_sum]
  symm
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)

/-- **The points under a relative unit**: `w_a = e z_a`. -/
def relPoints (e : K.H → ℂ) (a : Fin MU.blocks) : K.H → ℂ := K.vmul e (blockUnit MU a)

variable {MU} {e : K.H → ℂ}

/-- **The points under a central idempotent are orthogonal idempotents.** -/
theorem relPoints_orth (hassoc : ∀ x y w : K.H → ℂ, K.vmul (K.vmul x y) w = K.vmul x (K.vmul y w))
    (hPe : K.P *ᵥ e = e) (hee : K.vmul e e = e) (a b : Fin MU.blocks) :
    K.vmul (relPoints MU e a) (relPoints MU e b) = if a = b then relPoints MU e a else 0 := by
  have hc := vmul_blockUnit_comm MU a hPe
  have h1 : K.vmul (relPoints MU e a) (relPoints MU e b) =
      K.vmul e (K.vmul (blockUnit MU a) (blockUnit MU b)) := by
    unfold relPoints
    rw [hassoc, ← hassoc (blockUnit MU a), hc, hassoc, ← hassoc e e, hee]
  rw [h1, vmul_blockUnit]
  by_cases h : a = b
  · simp only [h, ite_true]; rfl
  · simp only [h, ite_false, vmul_zero_right']

/-- **The points under a central idempotent lie under it.** -/
theorem relPoints_under (hassoc : ∀ x y w : K.H → ℂ, K.vmul (K.vmul x y) w = K.vmul x (K.vmul y w))
    (hPe : K.P *ᵥ e = e) (hee : K.vmul e e = e) (a : Fin MU.blocks) :
    K.vmul (relPoints MU e a) e = relPoints MU e a := by
  unfold relPoints
  rw [hassoc, vmul_blockUnit_comm MU a hPe, ← hassoc, hee]

/-- **The points under a relative unit sum to it.** -/
theorem relPoints_sum (hunit : K.vmul e (fun h => K.η h ()) = e) :
    ∑ a, relPoints MU e a = e := by
  unfold relPoints
  rw [← vmul_sum_right', sum_blockUnit, hunit]

end FrobCode

end SymPlGH.Evaluation.Odd.Codes
