module

public import SymPlGH.Core.Finite.FiniteLaurentRowClearing
public import SymPlGH.Core.ConjugatePolynomialSupport
public import SymPlGH.Core.PolynomialScaledUnitary

/-!
# Fixed support of the two Laurent Grams near one exact point

The Gram entries become polynomials in paired variables after
clearing once on the whole table. One rational complex point
simultaneously realizes each nonzero symbolic Gram entry and avoids
a prescribed nonzero polynomial, such as a quotient determinant.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open MvPolynomial
open scoped Matrix

variable {τ : Type*} [Fintype τ] {m n : ℕ}

/-- There is a preconnected open neighbourhood of a rational point on which all coordinates are
    nonzero, `avoid` does not vanish, and the zero patterns of `D z * (D z)ᴴ` and `(D z)ᴴ * D z`
    are those at the point. -/
theorem exists_finiteLaurentGram_neighbourhood_core
    (phase : Fin m → Fin n → ℂ) (exponent : Fin m → Fin n → τ → ℤ)
    (avoid : MvPolynomial τ ℂ) (avoidLive : avoid ≠ 0) :
    let D (z : τ → ℂ) := Matrix.of (finiteLaurentRowTable phase exponent z)
    ∃ (U : Set (τ → ℂ)) (z₀ : τ → ℂ),
      IsOpen U ∧ IsPreconnected U ∧ z₀ ∈ U ∧
      z₀ ∈ Set.range (fun p : τ → ℚ × ℚ => fun t => (p t).1 + Complex.I * ((p t).2 : ℂ)) ∧
      ∀ z ∈ U, (∀ t, z t ≠ 0) ∧ eval z avoid ≠ 0 ∧
        (∀ i j, (D z * (D z)ᴴ) i j ≠ 0 ↔ (D z₀ * (D z₀)ᴴ) i j ≠ 0) ∧
        (∀ i j, ((D z)ᴴ * D z) i j ≠ 0 ↔ ((D z₀)ᴴ * D z₀) i j ≠ 0) := by
  classical
  intro D
  let A := Matrix.of (finiteLaurentClearedPolynomial phase exponent)
  let parameters : (Fin m × Fin m) ⊕ ((Fin n × Fin n) ⊕ Unit) → MvPolynomial (τ ⊕ τ) ℂ
    | .inl (i,j) => polynomialGramPair A i j
    | .inr (.inl (i,j)) => polynomialGramPair Aᵀ j i
    | .inr (.inr _) => rename Sum.inl avoid
  obtain ⟨U, z₀, openU, connected, hz₀, exact₀, support⟩ :=
    exists_open_neighbourhood_conjugatePolynomialSupport parameters
  have same (z : τ → ℂ) (hz : z ∈ U) (i) :
      eval (Sum.elim z (star ∘ z)) (parameters i) ≠ 0 ↔
        eval (Sum.elim z₀ (star ∘ z₀)) (parameters i) ≠ 0 :=
    ((support z hz).2 i).trans ((support z₀ hz₀).2 i).symm
  have evalAvoid (z : τ → ℂ) :
      eval (Sum.elim z (star ∘ z)) (parameters (.inr (.inr ()))) = eval z avoid :=
    eval_rename Sum.inl (Sum.elim z (star ∘ z)) avoid
  have polynomialLive : parameters (.inr (.inr ())) ≠ 0 := by
    intro zero
    apply avoidLive
    apply rename_injective (Sum.inl : τ → τ ⊕ τ) Sum.inl_injective
    change rename Sum.inl avoid = 0 at zero
    simpa only [map_zero] using zero
  have left (z : τ → ℂ) (hz : z ∈ U) (i j : Fin m) :
      eval (Sum.elim z (star ∘ z)) (parameters (.inl (i,j))) ≠ 0 ↔
        (D z * (D z)ᴴ) i j ≠ 0 := by
    let c := finiteLaurentClearingScalar exponent z
    have cLive : c ≠ 0 := finiteLaurentClearingScalar_ne_zero exponent z (support z hz).1
    have read := polynomialGramPair_eval A z z
    rw [show A.map (eval z) = c • D z from
      finiteLaurentClearedMatrix_eval phase exponent z (support z hz).1,
      Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul] at read
    have entry := congrArg (fun X : Matrix (Fin m) (Fin m) ℂ => X i j) read
    change eval (Sum.elim z (star ∘ z)) (parameters (.inl (i,j))) =
      c * star c * (D z * (D z)ᴴ) i j at entry
    rw [entry, mul_ne_zero_iff]
    exact and_iff_right (mul_ne_zero cLive (star_ne_zero.mpr cLive))
  have right (z : τ → ℂ) (hz : z ∈ U) (i j : Fin n) :
      eval (Sum.elim z (star ∘ z)) (parameters (.inr (.inl (i,j)))) ≠ 0 ↔
        ((D z)ᴴ * D z) i j ≠ 0 := by
    let c := finiteLaurentClearingScalar exponent z
    have cLive : c ≠ 0 := finiteLaurentClearingScalar_ne_zero exponent z (support z hz).1
    have read := congrArg Matrix.transpose (polynomialGramPair_eval Aᵀ z z)
    rw [Matrix.transpose_map, Matrix.transpose_mul, Matrix.transpose_conjTranspose,
      Matrix.transpose_transpose, ← Matrix.conjTranspose_transpose,
      Matrix.transpose_transpose] at read
    rw [show A.map (eval z) = c • D z from
      finiteLaurentClearedMatrix_eval phase exponent z (support z hz).1,
      Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul] at read
    have entry := congrArg (fun X : Matrix (Fin n) (Fin n) ℂ => X i j) read
    change eval (Sum.elim z (star ∘ z)) (parameters (.inr (.inl (i,j)))) =
      star c * c * ((D z)ᴴ * D z) i j at entry
    rw [entry, mul_ne_zero_iff]
    exact and_iff_right (mul_ne_zero (star_ne_zero.mpr cLive) cLive)
  refine ⟨U, z₀, openU, connected, hz₀, exact₀, fun z hz =>
    ⟨(support z hz).1, ?_, fun i j => ?_, fun i j => ?_⟩⟩
  · intro zero
    exact ((support z hz).2 (.inr (.inr ()))).mpr polynomialLive ((evalAvoid z).trans zero)
  · exact (left z hz i j).symm.trans ((same z hz (.inl (i,j))).trans (left z₀ hz₀ i j))
  · exact (right z hz i j).symm.trans ((same z hz (.inr (.inl (i,j)))).trans (right z₀ hz₀ i j))

end SymPlGH
