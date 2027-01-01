module

public import SymPlGH.Core.TorsionLaurentCharacterLines

/-!
# Torsion specializations preserving nonzero cross minors

A finite collection of Laurent minors can be kept nonzero at a
common tuple of roots of unity. A common monomial clears all the
negative exponents. Density on the torsion points then applies to
the product of the tests that are nonzero at the original tuple.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

variable {K J : Type*} [Field K] [CharZero K] [IsSepClosed K] [Fintype J]
variable {q : ℕ}

omit [CharZero K] [IsSepClosed K] in
/-- An element of finite order is nonzero. -/
theorem finiteOrder_ne_zero {x : K} (h : IsOfFinOrder x) : x ≠ 0 := by
  obtain ⟨n, positive, hp⟩ := h.exists_pow_eq_one
  intro zero
  rw [zero, zero_pow positive.ne'] at hp
  exact zero_ne_one hp

omit [Fintype J] in
/-- A finite family of nonzero polynomials is simultaneously nonzero
at some tuple of roots of unity. -/
theorem exists_torsionTuple_avoiding_finite_polynomials
    {I : Type*} [Fintype I] (p : I → MvPolynomial J K) (nonzero : ∀ i, p i ≠ 0) :
    ∃ z : J → K, (∀ j, IsOfFinOrder (z j)) ∧
      ∀ i, MvPolynomial.eval z (p i) ≠ 0 := by
  classical
  let product := ∏ i, p i
  have nonzeroProd : product ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => nonzero i)
  have avoids : ∃ z : J → K, (∀ j, IsOfFinOrder (z j)) ∧
      MvPolynomial.eval z product ≠ 0 := by
    by_contra absent
    apply nonzeroProd
    apply MvPolynomial.funext_set
      (fun _ => {x : K | IsOfFinOrder x}) (fun _ => infinite_setOf_isOfFinOrder K)
    intro z hz
    by_contra nonzeroEval
    exact absent ⟨z, fun j => hz j (Set.mem_univ j), nonzeroEval⟩
  obtain ⟨z, roots, evalNonzero⟩ := avoids
  refine ⟨z, roots, ?_⟩
  intro i zero
  apply evalNonzero
  rw [show product = ∏ i, p i from rfl, map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) zero

omit [CharZero K] [IsSepClosed K] in
private theorem clearedLaurent_minor_eval
    (phase : Fin q → Fin q → K) (exponent : Fin q → Fin q → J → ℤ)
    (z : J → K) (nonzero : ∀ j, z j ≠ 0) (i j a b : Fin q) :
    MvPolynomial.eval z
        (polynomialRowCrossMinor (finiteLaurentClearedPolynomial phase exponent) i j a b) =
      finiteLaurentClearingScalar exponent z ^ 2 *
        (finiteLaurentRowTable phase exponent z i a * finiteLaurentRowTable phase exponent z j b -
          finiteLaurentRowTable phase exponent z i b * finiteLaurentRowTable phase exponent z j a) := by
  simp only [polynomialRowCrossMinor, map_sub, map_mul,
    finiteLaurentClearedPolynomial_eval phase exponent z nonzero]
  ring

/-- At one torsion tuple all cross minors that are nonzero at the
original nonzero tuple remain nonzero. -/
theorem exists_torsionTuple_preserving_nonzero_LaurentMinors
    (phase : Fin q → Fin q → K) (exponent : Fin q → Fin q → J → ℤ)
    (original : J → K) (original_nonzero : ∀ j, original j ≠ 0) :
    ∃ z : J → K, (∀ j, IsOfFinOrder (z j)) ∧
      ∀ i j a b,
        finiteLaurentRowTable phase exponent original i a *
          finiteLaurentRowTable phase exponent original j b ≠
          finiteLaurentRowTable phase exponent original i b *
            finiteLaurentRowTable phase exponent original j a →
        finiteLaurentRowTable phase exponent z i a * finiteLaurentRowTable phase exponent z j b ≠
          finiteLaurentRowTable phase exponent z i b * finiteLaurentRowTable phase exponent z j a := by
  classical
  let M := finiteLaurentRowTable phase exponent original
  let minor (p : (Fin q × Fin q) × (Fin q × Fin q)) :=
    polynomialRowCrossMinor (finiteLaurentClearedPolynomial phase exponent) p.1.1 p.1.2 p.2.1 p.2.2
  let active (p : (Fin q × Fin q) × (Fin q × Fin q)) : Prop :=
    M p.1.1 p.2.1 * M p.1.2 p.2.2 ≠ M p.1.1 p.2.2 * M p.1.2 p.2.1
  let tests (p : (Fin q × Fin q) × (Fin q × Fin q)) :=
    if active p then minor p else 1
  have testsNonzero (p : (Fin q × Fin q) × (Fin q × Fin q)) : tests p ≠ 0 := by
    by_cases live : active p
    · change (if active p then minor p else 1) ≠ 0
      rw [ite_eq_left live]
      intro zero
      have h := congrArg (MvPolynomial.eval original) zero
      change MvPolynomial.eval original
        (polynomialRowCrossMinor (finiteLaurentClearedPolynomial phase exponent)
          p.1.1 p.1.2 p.2.1 p.2.2) = MvPolynomial.eval original 0 at h
      rw [clearedLaurent_minor_eval phase exponent original original_nonzero, map_zero] at h
      exact (mul_ne_zero
        (pow_ne_zero _ (finiteLaurentClearingScalar_ne_zero exponent original original_nonzero))
        (sub_ne_zero.mpr live)) h
    · simp [tests, live]
  obtain ⟨z, torsion, avoids⟩ := exists_torsionTuple_avoiding_finite_polynomials tests testsNonzero
  refine ⟨z, torsion, ?_⟩
  intro i j a b live zero
  let p := ((i, j), (a, b))
  have kept := avoids p
  have live' : active p := live
  simp only [tests, ite_eq_left live'] at kept
  apply kept
  change MvPolynomial.eval z
    (polynomialRowCrossMinor (finiteLaurentClearedPolynomial phase exponent) i j a b) = 0
  rw [clearedLaurent_minor_eval phase exponent z (fun t => finiteOrder_ne_zero (torsion t)),
    sub_eq_zero.mpr zero, mul_zero]

end SymPlGH
