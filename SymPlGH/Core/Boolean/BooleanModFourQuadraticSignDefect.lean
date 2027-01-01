module

public import SymPlGH.Core.Boolean.BooleanModFourQuadraticGaussCompare

/-!
# A single sign defect in a pair of quadratic readouts

A pair of real sign slices with a common polar form has matched
nonzero Gaussian magnitudes. With at least eight terms in the sum,
the even integer coefficients have magnitude at least four when
nonzero. A single sign change adds or subtracts two in one slice.
-/

@[expose] public section

namespace SymPlGH.Core

open LinearMap (BilinForm)

private theorem booleanSign_int_sum_even {I : Type*} [Fintype I]
    (phase : I → ZMod 2) (cardEven : Even (Fintype.card I)) :
    Even (∑ i : I, booleanSign (K := ℤ) (phase i)) := by
  let indicator (i : I) : ℤ := if phase i = 0 then 0 else 1
  have sign (i : I) : booleanSign (K := ℤ) (phase i) = 1 - 2 * indicator i := by
    by_cases zero : phase i = 0 <;> simp [indicator, booleanSign, zero]
  obtain ⟨k, twice⟩ := cardEven
  refine ⟨(k : ℤ) - ∑ i, indicator i, ?_⟩
  simp_rw [sign]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [twice, Nat.cast_add]
  ring

private theorem real_readout_defect (a b δ : ℝ) (large : 4 ≤ |a|)
    (compare : b = 0 ∨ |b| = |a|) (defect : δ = 2 ∨ δ = -2) :
    b + δ ≠ 0 ∧ |b + δ| ≠ |a| := by
  have aCases : a ≤ -4 ∨ 4 ≤ a := by
    by_cases h : 0 ≤ a
    · right
      simpa only [abs_of_nonneg h] using large
    · left
      rw [abs_of_nonpos (le_of_not_ge h)] at large
      linarith
  have bCases : b = 0 ∨ b = a ∨ b = -a := compare.imp_right abs_eq_abs.mp
  constructor
  · intro h
    rcases aCases with left | right <;> rcases bCases with zero | same | opposite <;>
      rcases defect with plus | minus <;> linarith
  · intro h
    rcases abs_eq_abs.mp h with equalReadout | oppositeReadout <;> rcases aCases with left | right <;>
      rcases bCases with zero | same | opposite <;> rcases defect with plus | minus <;> linarith

/-- If two quadratic sign slices have a common polar form, flipping
one sign in the second slice gives two nonzero values of unequal
magnitude whenever the first readout is nonzero and there are at
least eight terms in each slice. -/
theorem BooleanModFourQuadratic.realGauss_onePointDefect
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {B : BilinForm (ZMod 2) V} {L : AddSubgroup V} [Fintype L]
    (Q₀ Q₁ : BooleanModFourQuadratic B) (bits₀ bits₁ : L → ZMod 2)
    (signed₀ : ∀ x : L, Q₀ x.val = evenLift (bits₀ x))
    (signed₁ : ∀ x : L, Q₁ x.val = evenLift (bits₁ x))
    (large : 8 ≤ Fintype.card L) (cardEven : Even (Fintype.card L))
    (nonzero : (∑ x : L, fourthPhase Complex.I (Q₀ x.val)) ≠ 0)
    (δ : ℤ) (defect : δ = 2 ∨ δ = -2) :
    (∑ x : L, fourthPhase Complex.I (Q₁ x.val)) + (δ : ℂ) ≠ 0 ∧
      ‖(∑ x : L, fourthPhase Complex.I (Q₁ x.val)) + (δ : ℂ)‖ ≠
        ‖∑ x : L, fourthPhase Complex.I (Q₀ x.val)‖ := by
  let a : ℤ := ∑ x : L, booleanSign (K := ℤ) (bits₀ x)
  let b : ℤ := ∑ x : L, booleanSign (K := ℤ) (bits₁ x)
  have castSum (Q : BooleanModFourQuadratic B) (bits : L → ZMod 2)
      (signed : ∀ x : L, Q x.val = evenLift (bits x)) :
      (∑ x : L, fourthPhase Complex.I (Q x.val)) =
        ((∑ x : L, booleanSign (K := ℤ) (bits x) : ℤ) : ℂ) := by
    rw [Int.cast_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [signed, fourthPhase_evenLift Complex.I Complex.I_sq]
    simp [booleanSign]
  have castA : (∑ x : L, fourthPhase Complex.I (Q₀ x.val)) = (a : ℂ) := castSum Q₀ bits₀ signed₀
  have castB : (∑ x : L, fourthPhase Complex.I (Q₁ x.val)) = (b : ℂ) := castSum Q₁ bits₁ signed₁
  obtain ⟨lower, compare⟩ := Q₀.complexGauss_lower_and_compare Q₁ nonzero
  rw [castA, Complex.norm_intCast] at lower
  rw [castA, castB, Complex.norm_intCast, Complex.norm_intCast] at compare
  have enough : (8 : ℝ) ≤ |(a : ℝ)| ^ 2 := le_trans (by exact_mod_cast large) lower
  have magnitude : (4 : ℝ) ≤ |(a : ℝ)| := by
    by_contra! small
    have smallInt : |a| < 4 := by exact_mod_cast small
    have even := booleanSign_int_sum_even bits₀ cardEven
    change Even a at even
    obtain ⟨half, twice⟩ := even
    rw [abs_lt] at smallInt
    have atMostInt : |a| ≤ 2 := by rw [abs_le]; omega
    have atMost : |(a : ℝ)| ≤ 2 := by exact_mod_cast atMostInt
    have bounded := mul_nonneg (sub_nonneg.mpr atMost) (show 0 ≤ 2 + |(a : ℝ)| by positivity)
    nlinarith
  have modulus : (b : ℝ) = 0 ∨ |(b : ℝ)| = |(a : ℝ)| :=
    compare.imp_left (fun zero => by exact_mod_cast zero)
  have delta : (δ : ℝ) = 2 ∨ (δ : ℝ) = -2 := by
    exact defect.imp (fun plus => by exact_mod_cast plus) (fun minus => by exact_mod_cast minus)
  obtain ⟨nz, unequal⟩ := real_readout_defect (a : ℝ) (b : ℝ) (δ : ℝ) magnitude modulus delta
  rw [castA, castB, ← Int.cast_add, Complex.norm_intCast, Complex.norm_intCast]
  refine ⟨fun zero => nz (by exact_mod_cast zero), ?_⟩
  simpa only [Int.cast_add] using unequal

end SymPlGH.Core
