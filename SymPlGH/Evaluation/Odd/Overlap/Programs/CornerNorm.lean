module

public import SymPlGH.Evaluation.Parity.EvenField

/-!
# Square roots of positive norms in one extension field

Theorem 15.22 (all fixed algebraic data lie in one number field; any
nonzero column is chosen and normalized).

Finitely many elements of a record field whose complex readings are positive reals have square roots,
fixed by the conjugation, in one exact field with a conjugation, into which the record field embeds
compatibly with the conjugations and the complex embeddings (`exists_sqrtField`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace CornerBasis

open PlanarCounting.Statement (ExactFieldPresentation)

/-- Finitely many positive norms in a number field have square roots in one extension field with a
    compatible conjugation (Theorem 15.22). -/
theorem exists_sqrtField (L : ExactFieldPresentation) (conj : L.K →+* L.K)
    (hconj : ∀ z, L.complexEmbedding (conj z) = starRingEnd ℂ (L.complexEmbedding z))
    {A : Type} [Fintype A] (N : A → L.K) (x : A → ℝ) (hx : ∀ a, 0 < x a)
    (hN : ∀ a, L.complexEmbedding (N a) = (x a : ℂ)) :
    ∃ (E : ExactFieldPresentation) (ι : L.K →+* E.K) (conjE : E.K →+* E.K) (s : A → E.K),
      (∀ z, ι (conj z) = conjE (ι z)) ∧
      (∀ z, E.complexEmbedding (conjE z) = starRingEnd ℂ (E.complexEmbedding z)) ∧
      (∀ z, E.complexEmbedding (ι z) = L.complexEmbedding z) ∧
      (∀ a, s a * s a = ι (N a)) ∧ (∀ a, conjE (s a) = s a) ∧ (∀ a, s a ≠ 0) := by
  have halg : ∀ a, IsAlgebraic ℚ ((Real.sqrt (x a) : ℝ) : ℂ) := by
    intro a
    refine IsAlgebraic.of_pow (n := 2) two_pos ?_
    rw [← Complex.ofReal_pow, Real.sq_sqrt (hx a).le, ← hN a]
    exact L.isAlgebraic_complexEmbedding (N a)
  obtain ⟨E, ι₁, _, w, conjE, h1, _, hw, hc⟩ :=
    SymPlGH.Evaluation.Parity.exists_commonConjugateField L L (fun a => ((Real.sqrt (x a) : ℝ) : ℂ)) halg
  have hinj := E.complexEmbedding.injective
  refine ⟨E, ι₁.toRingHom, conjE, w, fun z => ?_, hc, h1, fun a => ?_, fun a => ?_, fun a => ?_⟩
  · apply hinj
    change E.complexEmbedding (ι₁ (conj z)) = E.complexEmbedding (conjE (ι₁ z))
    rw [h1, hc, h1, hconj]
    rfl
  · apply hinj
    change E.complexEmbedding (w a * w a) = E.complexEmbedding (ι₁ (N a))
    rw [map_mul, hw, h1, hN, ← Complex.ofReal_mul, Real.mul_self_sqrt (hx a).le]
  · apply hinj
    rw [hc, hw]
    exact Complex.conj_ofReal _
  · intro h0
    have := congrArg E.complexEmbedding h0
    rw [hw, map_zero, Complex.ofReal_eq_zero] at this
    exact (Real.sqrt_pos.mpr (hx a)).ne' this

end CornerBasis

end SymPlGH.Evaluation.Odd.Overlap
