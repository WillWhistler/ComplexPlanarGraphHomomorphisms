module

public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticQuotientPolar
public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticPhaseInverse

/-!
# Exact shift of a finite quadratic Gauss sum

A polar character represented by a group element changes a complete
quadratic sum by the inverse phase at that element. The identity
tracks the complex scalar exactly and works at even exponent and at
zero total sum.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical

variable {A : Type*} [AddCommGroup A]
variable {L : AddSubgroup A} {q : L → ℂ}

/-- Multiplying one quadratic summand by the polar character of a
fixed element is the exact translated summand. -/
theorem GroupCopyQuadraticPhase.mul_polar_eq_shift
    (hq : GroupCopyQuadraticPhase L q) (t h : L) :
    q h * groupCopyPolarization L q t h =
      (q t)⁻¹ * q (h + t) := by
  unfold groupCopyPolarization
  rw [add_comm h t]
  field_simp [hq.ne_zero t, hq.ne_zero h]

/-- Exact finite quadratic Gauss-shift identity, with no nonzero-sum
assumption or normalization factor. -/
theorem GroupCopyQuadraticPhase.sum_mul_polar
    [Fintype L]
    (hq : GroupCopyQuadraticPhase L q) (t : L) :
    (∑ h : L, q h * groupCopyPolarization L q t h) =
      (q t)⁻¹ * ∑ h : L, q h := by
  classical
  calc
    (∑ h : L, q h * groupCopyPolarization L q t h) =
        ∑ h : L, (q t)⁻¹ * q (h + t) := by
      apply Finset.sum_congr rfl
      intro h _
      exact hq.mul_polar_eq_shift t h
    _ = (q t)⁻¹ * ∑ h : L, q (h + t) := by
      rw [Finset.mul_sum]
    _ = (q t)⁻¹ * ∑ h : L, q h := by
      congr 1
      exact Fintype.sum_equiv (Equiv.addRight t)
        (fun h : L => q (h + t)) (fun h : L => q h)
        (fun _ => rfl)

end SymPlGH.Core
