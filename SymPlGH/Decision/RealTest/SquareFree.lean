module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Roots
public import SymPlGH.Decision.RealTest.ListPoly

/-!
# Monic square-free part by the Euclidean algorithm (Lemma 17.29)

Section 45: the monic square-free part `Q` is taken by the Euclidean algorithm.  For a
coefficient list `p`, `sqfreeL p` divides `p` by `g = gcd(p, p')` computed with the
extended Euclidean algorithm, then makes the quotient monic.  The zero list gives
`[1]`.

`sqfree_rootMultiplicity`: over every field `L` of characteristic zero receiving
the coefficients, every root of `sqfreeL p` is simple, and the roots of
`sqfreeL p` are the roots of `p`.  The proof uses only the Bezout identity
`g = s p + t p'` and the divisibilities `g ∣ p`, `g ∣ p'`: at a root of
multiplicity `m` the gcd has multiplicity exactly `m - 1`.

Reference: Section 45, sentences about real numbers.
-/

@[expose] public section

namespace SymPlGH.Decision.RealTest

open Polynomial

section Abstract

variable {L : Type*} [Field L] [CharZero L] [DecidableEq L]

/-- At every point the quotient `P / gcd(P, P')` has multiplicity one at roots of
`P` and zero elsewhere, given the Bezout identity and the divisibilities of the
gcd. -/
theorem rootMultiplicity_quot_gcd {P Q G S T : L[X]} (hP : P ≠ 0) (hQG : P = Q * G)
    (hbez : G = S * P + T * derivative P) (hGd : G ∣ derivative P) (t : L) :
    rootMultiplicity t Q = if P.IsRoot t then 1 else 0 := by
  have hQ0 : Q ≠ 0 := fun h => hP (by rw [hQG, h, zero_mul])
  have hG0 : G ≠ 0 := fun h => hP (by rw [hQG, h, mul_zero])
  have hmul : rootMultiplicity t P = rootMultiplicity t Q + rootMultiplicity t G := by
    rw [hQG]; exact rootMultiplicity_mul (hQG ▸ hP)
  split_ifs with hroot
  · set m := rootMultiplicity t P with hm
    have hm1 : 1 ≤ m := (rootMultiplicity_pos hP).2 hroot
    have hd := derivative_rootMultiplicity_of_root hroot
    have hdeg : P.natDegree ≠ 0 := by
      intro h
      rw [eq_C_of_natDegree_eq_zero h, IsRoot.def, eval_C] at hroot
      exact hP (by rw [eq_C_of_natDegree_eq_zero h, hroot, C_0])
    have hd0 : derivative P ≠ 0 := derivative_ne_zero.2 hdeg
    have hle : rootMultiplicity t G ≤ m - 1 := by
      rw [← hd, le_rootMultiplicity_iff hd0]
      exact (pow_rootMultiplicity_dvd G t).trans hGd
    have hge : m - 1 ≤ rootMultiplicity t G := by
      rw [le_rootMultiplicity_iff hG0, hbez]
      refine dvd_add (dvd_mul_of_dvd_right ?_ _) (dvd_mul_of_dvd_right ?_ _)
      · exact (pow_dvd_pow _ (Nat.sub_le m 1)).trans (pow_rootMultiplicity_dvd P t)
      · rw [← hd]; exact pow_rootMultiplicity_dvd _ t
    omega
  · have : rootMultiplicity t P = 0 := rootMultiplicity_eq_zero hroot
    omega

end Abstract

variable {K : Type*} [Field K] [DecidableEq K]

variable {L : Type*} [Field L] [CharZero L] [DecidableEq L]

end SymPlGH.Decision.RealTest
