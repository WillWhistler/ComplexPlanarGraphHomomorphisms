module

public import SymPlGH.Hardness.Ordinary.MomentChart
public import Mathlib.FieldTheory.AlgebraicClosure

/-!
# The readers of a moment are algebraic

Lemma 37.4 and Theorem 37.6: the numbers of
the supported form lie in one number field. Here: the character tables
`U_i` have roots of unity as entries (`(O, *_i)` is a finite group and
`U_i(a, ·)` a character of it), the moments are sums of roots of unity, the
gauge is a sign, so every reader coefficient `d_k(i, p, x)` and its modulus
are algebraic.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Moments

open SymPlGH.Hardness.Ordinary
open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open scoped BigOperators ComplexConjugate

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}
  (C : SeparatedChart P L X)

/-- The algebraic numbers in `ℂ`. -/
abbrev algC : IntermediateField ℚ ℂ := algebraicClosure ℚ ℂ

/-- A complex number lies in `algC` exactly when it is algebraic over `ℚ`. -/
theorem mem_algC {z : ℂ} : z ∈ algC ↔ IsAlgebraic ℚ z := mem_algebraicClosure_iff

/-- The algebraic numbers are closed under complex conjugation. -/
theorem conj_mem_algC {z : ℂ} (h : z ∈ algC) : conj z ∈ algC :=
  mem_algC.mpr ((mem_algC.mp h).algHom (Complex.conjAe.restrictScalars ℚ).toAlgHom)

/-- Every root of unity is algebraic. -/
theorem torsion_mem_algC {z : ℂ} (h : ∃ k, 0 < k ∧ z ^ k = 1) : z ∈ algC := by
  obtain ⟨k, hk, hz⟩ := h
  exact mem_algC.mpr (IsAlgebraic.of_pow hk (by rw [hz]; exact isAlgebraic_one))

/-- The iterated product `k^m` in `(O, *_i)`, starting at the identity `i`. -/
def outerPow (i k : Fin C.h) : ℕ → Fin C.h
  | 0 => i
  | m + 1 => C.mul i (outerPow i k m) k

/-- The character table at an outer power is the power of the entry. -/
theorem u_outerPow (i a k : Fin C.h) (m : ℕ) : C.U i a (outerPow C i k m) = C.U i a k ^ m := by
  induction m with
  | zero => simp [outerPow, C.U_one]
  | succ m ih => rw [outerPow, C.U_mul, ih, pow_succ]

/-- Every entry of a character table is nonzero. -/
theorem U_ne_zero (i a k : Fin C.h) : C.U i a k ≠ 0 := by
  obtain ⟨k', hk'⟩ := C.mul_inv i k
  intro h
  have := C.U_mul i a k k'
  rw [hk', C.U_one, h, zero_mul] at this
  exact one_ne_zero this

/-- The entries of the character tables are roots of unity. -/
theorem u_torsion (i a k : Fin C.h) : ∃ m, 0 < m ∧ C.U i a k ^ m = 1 := by
  obtain ⟨m1, m2, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite (outerPow C i k)
  have e := congrArg (C.U i a) heq
  rw [u_outerPow, u_outerPow] at e
  have hz := U_ne_zero C i a k
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨m2 - m1, by omega, ?_⟩
    have : C.U i a k ^ m2 = C.U i a k ^ m1 * C.U i a k ^ (m2 - m1) := by
      rw [← pow_add]; congr 1; omega
    rw [this] at e
    exact (mul_eq_left₀ (pow_ne_zero _ hz)).mp e.symm
  · refine ⟨m1 - m2, by omega, ?_⟩
    have : C.U i a k ^ m1 = C.U i a k ^ m2 * C.U i a k ^ (m1 - m2) := by
      rw [← pow_add]; congr 1; omega
    rw [this] at e
    exact (mul_eq_left₀ (pow_ne_zero _ hz)).mp e

/-- Every field value of the separated chart is algebraic. -/
theorem field_mem_algC (n : ℕ) (i : Fin C.h) (p : Fin C.s) (x : Cube C.e) (a : Fin C.h) :
    field C n i p x a ∈ algC := by
  unfold field classMoment
  refine algC.mul_mem (pow_mem ?_ _) (algC.sum_mem fun y _ => pow_mem ?_ _)
  · rcases C.gauge_sign (colour C i p x a) with h | h <;> rw [h]
    · exact algC.one_mem
    · exact algC.neg_mem algC.one_mem
  · exact torsion_mem_algC (L.rowPhase_torsion y)

/-- Every cable value of the separated chart is algebraic. -/
theorem cab_mem_algC (n : ℕ) (b : Cable C) (x : Cube C.e) : cab C n b x ∈ algC := by
  unfold cab reader
  refine algC.mul_mem (algC.inv_mem (algC.natCast_mem _)) (algC.sum_mem fun a _ => ?_)
  exact algC.mul_mem (conj_mem_algC (torsion_mem_algC (u_torsion C _ _ _)))
    (field_mem_algC C _ _ _ _ _)

/-- The squared modulus of every cable value is algebraic. -/
theorem normSq_cab_mem_algC (n : ℕ) (b : Cable C) (x : Cube C.e) :
    ((Complex.normSq (cab C n b x) : ℝ) : ℂ) ∈ algC := by
  rw [Complex.normSq_eq_conj_mul_self]
  exact algC.mul_mem (conj_mem_algC (cab_mem_algC C n b x)) (cab_mem_algC C n b x)

/-- The square root of a nonnegative algebraic real number is algebraic. -/
theorem sqrt_mem_algC {r : ℝ} (hr : 0 ≤ r) (h : ((r : ℝ) : ℂ) ∈ algC) :
    ((Real.sqrt r : ℝ) : ℂ) ∈ algC := by
  refine mem_algC.mpr (IsAlgebraic.of_pow (n := 2) two_pos ?_)
  rw [← Complex.ofReal_pow, Real.sq_sqrt hr]
  exact mem_algC.mp h

end SymPlGH.Hardness.Ordinary.Moments
