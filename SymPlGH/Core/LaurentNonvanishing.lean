module

public import SymPlGH.Core.Finite.FiniteLaurentRowClearing
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.Order.GroupWithZero.Basic

/-!
# Simultaneous avoidance on an algebraic Laurent torus

A finite family of nonzero polynomials admits one common
nonzero-coordinate sample. A nonconstant Laurent character
has a nonzero polynomial test for avoiding a prescribed value.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open MvPolynomial
open scoped Classical BigOperators

variable {K T I : Type} [Field K]

/-- Finitely many nonzero polynomials over an infinite field have a common nonvanishing point on
    the torus. -/
theorem exists_torus_eval_ne_zero [Infinite K] [Fintype I]
    (p : I → MvPolynomial T K) (nonzero : ∀ i, p i ≠ 0) :
    ∃ z : T → K, (∀ t, z t ≠ 0) ∧ ∀ i, eval z (p i) ≠ 0 := by
  let P := ∏ i, p i
  have live : P ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => nonzero i)
  have sample : ∃ z : T → K, (∀ t, z t ≠ 0) ∧ eval z P ≠ 0 := by
    by_contra! empty
    apply live
    let U : Set K := Set.univ \ {0}
    have infinite : U.Infinite := Set.infinite_univ.sdiff (Set.finite_singleton _)
    apply MvPolynomial.funext_set (fun _ : T => U) (fun _ => infinite)
    intro z member
    rw [map_zero]
    exact empty z (fun t => (member t (Set.mem_univ _)).2)
  obtain ⟨z,zLive,evalLive⟩ := sample
  refine ⟨z,zLive,?_⟩
  rw [show P = ∏ i, p i from rfl,map_prod] at evalLive
  exact fun i => Finset.prod_ne_zero_iff.mp evalLive i (Finset.mem_univ i)

variable [Fintype T] [CharZero K]

private theorem two_zpow_ne_one {n : ℤ} (nonzero : n ≠ 0) : (2 : K) ^ n ≠ 1 := by
  intro eq
  have read : algebraMap ℚ K ((2 : ℚ) ^ n) = 1 := by
    rw [map_zpow₀]
    simpa using eq
  have onRat : (2 : ℚ) ^ n = 1 := (algebraMap ℚ K).injective (read.trans (map_one _).symm)
  exact nonzero ((zpow_eq_one_iff_right₀ (by norm_num : (0 : ℚ) ≤ 2) (by norm_num)).mp onRat)

private theorem exists_laurent_value_ne_one (e : T → ℤ) (nontrivial : e ≠ 0) (a : K) :
    ∃ z : T → K, (∀ t, z t ≠ 0) ∧ a * (∏ t, z t ^ e t) ≠ 1 := by
  by_cases h : a = 1
  · obtain ⟨i,live⟩ := Function.ne_iff.mp nontrivial
    let z (t : T) : K := if t = i then 2 else 1
    have nz (t : T) : z t ≠ 0 := by by_cases b : t = i <;> simp [z,b]
    have read : (∏ t, z t ^ e t) = (2 : K) ^ e i := by
      rw [Finset.prod_eq_single i]
      · simp [z]
      · intro j _ different
        simp [z,different]
      · simp
    refine ⟨z,nz,?_⟩
    rw [h,one_mul,read]
    exact two_zpow_ne_one (K := K) live
  · exact ⟨1, fun _ => one_ne_zero, by simpa using h⟩

/-- Clearing the exponents tests whether the given multiple of a
nonconstant Laurent character equals one. -/
theorem exists_nonzero_laurent_character_test (e : T → ℤ) (nontrivial : e ≠ 0) (a : K) :
    ∃ p : MvPolynomial T K, p ≠ 0 ∧
      ∀ z : T → K, (∀ t, z t ≠ 0) →
        (eval z p ≠ 0 ↔ a * (∏ t, z t ^ e t) ≠ 1) := by
  let exp (_ : Fin 1) (j : Fin 2) : T → ℤ := if j = 0 then e else 0
  let coef (_ : Fin 1) (j : Fin 2) := if j = 0 then a else 1
  let P := finiteLaurentClearedPolynomial coef exp
  let p := P 0 0 - P 0 1
  have read (z : T → K) (live : ∀ t, z t ≠ 0) :
      eval z p = finiteLaurentClearingScalar exp z * (a * (∏ t, z t ^ e t) - 1) := by
    unfold p P
    rw [map_sub,finiteLaurentClearedPolynomial_eval _ _ _ live,
      finiteLaurentClearedPolynomial_eval _ _ _ live, mul_sub]
    simp [finiteLaurentRowTable,exp,coef]
  have test (z : T → K) (live : ∀ t, z t ≠ 0) :
      eval z p ≠ 0 ↔ a * (∏ t, z t ^ e t) ≠ 1 := by
    rw [read z live,mul_ne_zero_iff,sub_ne_zero]
    exact and_iff_right (finiteLaurentClearingScalar_ne_zero exp z live)
  obtain ⟨z,live,different⟩ := exists_laurent_value_ne_one e nontrivial a
  exact ⟨p,fun zero => (test z live).mpr different (by rw [zero,map_zero]),test⟩

end SymPlGH
