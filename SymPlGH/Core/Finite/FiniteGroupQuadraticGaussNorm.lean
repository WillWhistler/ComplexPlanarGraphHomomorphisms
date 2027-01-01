module

public import SymPlGH.Core.Finite.FiniteGroupQuadraticRadical
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Magnitude of a finite quadratic Gauss sum

The polar character sum detects the radical exactly. Consequently the
squared complex norm of a normalized quadratic sum is the carrier size
times the radical size. This is a semantic identity, not a costed
algorithm for producing the sum or its exact phase.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical

variable {A : Type*} [AddCommGroup A] [Fintype A]

/-- A nontrivial polar character has zero complete sum. -/
theorem groupPolar_sum_zero_of_not_radical
    (q : A → Circle) (hqzero : q 0 = 1)
    (hleft : ∀ x y z,
      groupPolar q (x + y) z =
        groupPolar q x z * groupPolar q y z)
    (x : A)
    (hx : x ∉ groupQuadraticRadical q hqzero hleft) :
    (∑ y : A, ((groupPolar q x y : Circle) : ℂ)) = 0 := by
  classical
  have hright : ∀ a b c,
      groupPolar q a (b + c) =
        groupPolar q a b * groupPolar q a c := by
    intro a b c
    rw [groupPolar_comm q a (b + c), hleft b c a,
      groupPolar_comm q b a, groupPolar_comm q c a]
  obtain ⟨z, hz⟩ : ∃ z : A, groupPolar q x z ≠ 1 := by
    simpa only [mem_groupQuadraticRadical_iff, not_forall] using hx
  let S : ℂ := ∑ y : A, ((groupPolar q x y : Circle) : ℂ)
  have hshift : (∑ y : A, ((groupPolar q x (y + z) : Circle) : ℂ)) = S := by
    simpa only [S] using
      (Fintype.sum_equiv (Equiv.addRight z)
        (fun y : A => ((groupPolar q x (y + z) : Circle) : ℂ))
        (fun y : A => ((groupPolar q x y : Circle) : ℂ)) (fun _ => rfl))
  have hprod : S * ((groupPolar q x z : Circle) : ℂ) = S := by
    calc
      S * ((groupPolar q x z : Circle) : ℂ) =
          ∑ y : A,
            ((groupPolar q x y : Circle) : ℂ) *
              ((groupPolar q x z : Circle) : ℂ) := by
              dsimp [S]
              rw [Finset.sum_mul]
      _ = ∑ y : A, ((groupPolar q x (y + z) : Circle) : ℂ) := by
        apply Finset.sum_congr rfl
        intro y _
        rw [hright]
        rfl
      _ = S := hshift
  exact eq_zero_of_mul_eq_self_right
    (by intro h; exact hz (Circle.coe_injective (by simpa using h))) hprod

/-- The complete polar sum equals the carrier size precisely on the
radical, including the degenerate case. -/
theorem groupPolar_sum_eq_ite_radical
    (q : A → Circle) (hqzero : q 0 = 1)
    (hleft : ∀ x y z,
      groupPolar q (x + y) z =
        groupPolar q x z * groupPolar q y z)
    (x : A) :
    (∑ y : A, ((groupPolar q x y : Circle) : ℂ)) =
      if x ∈ groupQuadraticRadical q hqzero hleft then
        (Fintype.card A : ℂ) else 0 := by
  classical
  split_ifs with hx
  · have hterm (y : A) : ((groupPolar q x y : Circle) : ℂ) = 1 := by
      rw [hx y]
      rfl
    simp [hterm]
  · exact groupPolar_sum_zero_of_not_radical q hqzero hleft x hx

omit [Fintype A] in
/-- A shifted quadratic coefficient is its base phase times one
polar character value. -/
theorem quadratic_shift_conj
    (q : A → Circle) (x y : A) :
    (q (x + y) : ℂ) * star (q y : ℂ) =
      (q x : ℂ) * ((groupPolar q x y : Circle) : ℂ) := by
  have hcircle : q (x + y) * (q y)⁻¹ =
      q x * groupPolar q x y := by
    simp only [groupPolar, div_eq_mul_inv, mul_inv_rev]
    symm
    calc
      q x * (q (x + y) * ((q y)⁻¹ * (q x)⁻¹)) =
          (q x * (q x)⁻¹) * (q (x + y) * (q y)⁻¹) := by ac_rfl
      _ = q (x + y) * (q y)⁻¹ := by simp
  have h := congrArg (fun z : Circle => (z : ℂ)) hcircle
  simpa only [Circle.coe_mul, Circle.coe_inv_eq_conj, Complex.star_def] using h

/-- The exact character-sensitive squared magnitude formula. In
particular, it also covers cancellation by a nontrivial radical
character. -/
theorem groupQuadraticGauss_mul_conj_eq_radical_phase_sum
    (q : A → Circle) (hqzero : q 0 = 1)
    (hleft : ∀ x y z,
      groupPolar q (x + y) z =
        groupPolar q x z * groupPolar q y z) :
    (∑ x : A, (q x : ℂ)) * star (∑ x : A, (q x : ℂ)) =
      (Fintype.card A : ℂ) *
        ∑ r : groupQuadraticRadical q hqzero hleft, (q r.val : ℂ) := by
  classical
  let S : ℂ := ∑ x : A, (q x : ℂ)
  have hdouble : S * star S =
      ∑ x : A, ∑ y : A,
        (q (x + y) : ℂ) * star (q y : ℂ) := by
    have hstar : star S = ∑ y : A, star (q y : ℂ) := by
      simp [S]
    calc
      S * star S =
          ∑ y : A, ∑ a : A, (q a : ℂ) * star (q y : ℂ) := by
            rw [hstar, Finset.mul_sum]
            simp only [S, Finset.sum_mul]
      _ = ∑ y : A, ∑ x : A,
          (q (x + y) : ℂ) * star (q y : ℂ) := by
            apply Finset.sum_congr rfl
            intro y _
            exact (Fintype.sum_equiv (Equiv.addRight y)
              (fun x : A => (q (x + y) : ℂ) * star (q y : ℂ))
              (fun a : A => (q a : ℂ) * star (q y : ℂ))
              (fun _ => rfl)).symm
      _ = ∑ x : A, ∑ y : A,
          (q (x + y) : ℂ) * star (q y : ℂ) := Finset.sum_comm
  rw [hdouble]
  simp only [quadratic_shift_conj, ← Finset.mul_sum]
  -- Only radical terms survive the inner polar-character sums.
  simp_rw [groupPolar_sum_eq_ite_radical q hqzero hleft]
  simp only [mul_ite, mul_zero]
  calc
    (∑ x : A,
      if x ∈ groupQuadraticRadical q hqzero hleft then
        (q x : ℂ) * (Fintype.card A : ℂ) else 0) =
        (Fintype.card A : ℂ) *
          ∑ x : A,
            if x ∈ groupQuadraticRadical q hqzero hleft then
              (q x : ℂ) else 0 := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro x _
                split_ifs <;> simp [mul_comm]
    _ = (Fintype.card A : ℂ) *
          ∑ r : groupQuadraticRadical q hqzero hleft, (q r.val : ℂ) := by
            congr 1
            rw [← Finset.sum_filter]
            rw [← Finset.sum_subtype_eq_sum_filter]
            simp

/-- If the radical character is trivial, the squared magnitude is
exactly the carrier size times the radical size. -/
theorem groupQuadraticGauss_norm_sq_eq_card_mul_radical_card
    (q : A → Circle) (hqzero : q 0 = 1)
    (hleft : ∀ x y z,
      groupPolar q (x + y) z =
        groupPolar q x z * groupPolar q y z)
    (htrivial : ∀ r ∈ groupQuadraticRadical q hqzero hleft,
      q r = 1) :
    ‖∑ x : A, (q x : ℂ)‖ ^ 2 =
      (Fintype.card A : ℝ) *
        (Fintype.card (groupQuadraticRadical q hqzero hleft) : ℝ) := by
  classical
  have hsum :
      (∑ r : groupQuadraticRadical q hqzero hleft, (q r.val : ℂ)) =
        (Fintype.card (groupQuadraticRadical q hqzero hleft) : ℂ) := by
    simp [htrivial]
  have h := groupQuadraticGauss_mul_conj_eq_radical_phase_sum
    q hqzero hleft
  rw [hsum] at h
  apply Complex.ofReal_injective
  simpa only [Complex.star_def, Complex.mul_conj', Complex.ofReal_mul,
    Complex.ofReal_natCast, Complex.ofReal_pow] using h

/-- A quadratic sum whose radical character is trivial cannot
vanish, even when the polar form is degenerate. -/
theorem groupQuadraticGauss_ne_zero_of_radical_phase_one
    (q : A → Circle) (hqzero : q 0 = 1)
    (hleft : ∀ x y z,
      groupPolar q (x + y) z =
        groupPolar q x z * groupPolar q y z)
    (htrivial : ∀ r ∈ groupQuadraticRadical q hqzero hleft,
      q r = 1) :
    (∑ x : A, (q x : ℂ)) ≠ 0 := by
  intro hzero
  have hnorm := groupQuadraticGauss_norm_sq_eq_card_mul_radical_card
    q hqzero hleft htrivial
  rw [hzero] at hnorm
  norm_num at hnorm
  have hpos : 0 < Fintype.card {x : A // ∀ y, groupPolar q x y = 1} := by
    letI : Nonempty {x : A // ∀ y, groupPolar q x y = 1} :=
      ⟨⟨0, by simp [groupPolar, hqzero]⟩⟩
    exact Fintype.card_pos
  exact (Nat.ne_of_gt hpos) hnorm

end SymPlGH.Core
