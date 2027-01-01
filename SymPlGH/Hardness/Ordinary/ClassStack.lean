module

public import SymPlGH.Hardness.Ordinary.ClassAdjoinableReal

/-!
# Stacking closures with a common zero pattern

Theorem 34.5 and Section 36: an algebraic real class matrix in the closure of the words of finitely
many real adjoinable matrices with algebraic entries is real adjoinable,
when all words and the matrix share one zero pattern and are positive on
it (`RealAdjoinable.stack`).

A real adjoinable matrix with algebraic entries is read exactly by an
adjoinable class matrix (`RealAdjoinable.exists_exact`), so the words of
the real matrices are the complex readings of class networks
(`classNetworkValue_wordProduct`), and the closure point is paid by the
support closure step of `ClassAdjoinable`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open scoped Classical

variable {q : ℕ} {P : Presentation q} {L : OrdLift P}

/-- **Exact reading**: a real adjoinable matrix with algebraic entries is
the complex reading of an adjoinable class matrix, without scale. -/
theorem RealAdjoinable.exists_exact {M : Matrix (Fin L.order) (Fin L.order) ℝ}
    (hM : RealAdjoinable L M)
    (alg : ∀ a b, ∃ γ : Qbar, SymPlGH.Bridge.qbarComplexEmbedding γ = M a b) :
    ∃ R, ClassAdjoinable L R ∧ ∀ a b, SymPlGH.Bridge.qbarComplexEmbedding (R a b) = M a b := by
  obtain ⟨R, s, hs, hR, read⟩ := hM
  by_cases zero : ∀ a b, M a b = 0
  · refine ⟨R, hR, fun a b => ?_⟩
    rw [read, zero a b, mul_zero]
  · simp only [not_forall] at zero
    obtain ⟨a₀, b₀, h₀⟩ := zero
    obtain ⟨γ, hγ⟩ := alg a₀ b₀
    have hγ0 : γ ≠ 0 := by
      intro h
      rw [h, map_zero] at hγ
      exact h₀ (Complex.ofReal_injective hγ.symm)
    refine ⟨(γ / R a₀ b₀) • R, hR.smul _, fun a b => ?_⟩
    have hR0 : SymPlGH.Bridge.qbarComplexEmbedding (R a₀ b₀) ≠ 0 := by
      rw [read]
      exact Complex.ofReal_ne_zero.mpr (mul_ne_zero hs.ne' h₀)
    rw [Matrix.smul_apply, smul_eq_mul, map_mul, map_div₀, hγ, read, read]
    have h1 : (M a₀ b₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h₀
    have h2 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    push_cast
    field_simp

/-- The words of a family of real matrices under series composition. -/
def wordProductReal {n : ℕ} (Bs : Fin n → Matrix (Fin L.order) (Fin L.order) ℝ) :
    List (Fin n) → Matrix (Fin L.order) (Fin L.order) ℝ
  | [] => 1
  | i :: w => Bs i * wordProductReal Bs w

/-- The complex image of a word product of algebraic class matrices is the word product of their
    real readings. -/
theorem wordProduct_image {n : ℕ} (Rs : Fin n → Matrix (Fin L.order) (Fin L.order) Qbar)
    (Bs : Fin n → Matrix (Fin L.order) (Fin L.order) ℝ)
    (read : ∀ u a b, SymPlGH.Bridge.qbarComplexEmbedding (Rs u a b) = Bs u a b)
    (w : List (Fin n)) (a b : Fin L.order) :
    SymPlGH.Bridge.qbarComplexEmbedding (wordProduct Rs w a b) = wordProductReal Bs w a b := by
  induction w generalizing a b with
  | nil =>
    simp only [wordProduct, wordProductReal, Matrix.one_apply]
    split_ifs <;> simp
  | cons i w ih =>
    simp only [wordProduct, wordProductReal, Matrix.mul_apply, map_sum, map_mul, read, ih]
    push_cast
    rfl

/-- **Stacking closures with a common zero pattern** (Lemma 34.7). -/
theorem RealAdjoinable.stack {n : ℕ} (Bs : Fin n → Matrix (Fin L.order) (Fin L.order) ℝ)
    (hBs : ∀ u, RealAdjoinable L (Bs u))
    (algB : ∀ u a b, ∃ γ : Qbar, SymPlGH.Bridge.qbarComplexEmbedding γ = Bs u a b)
    (S : Fin L.order → Fin L.order → Prop)
    (words : ∀ i w a b, wordProductReal Bs (i :: w) a b ≠ 0 ↔ S a b)
    {M : Matrix (Fin L.order) (Fin L.order) ℝ}
    (zero : ∀ a b, ¬ S a b → M a b = 0) (positive : ∀ a b, S a b → 0 < M a b)
    (algM : ∀ a b, ∃ γ : Qbar, SymPlGH.Bridge.qbarComplexEmbedding γ = M a b)
    (member : (fun p : Fin L.order × Fin L.order => (M p.1 p.2 : ℂ)) ∈ SymPlGH.polynomialClosure
      ((fun W : Matrix (Fin L.order) (Fin L.order) ℝ =>
          fun p : Fin L.order × Fin L.order => (W p.1 p.2 : ℂ)) ''
        {W | ∃ i w, W = wordProductReal Bs (i :: w)})) :
    RealAdjoinable L M := by
  choose R hR readR using fun u => (hBs u).exists_exact (algB u)
  choose γ hγ using algM
  let Z : Matrix (Fin L.order) (Fin L.order) Qbar := fun a b => γ a b
  have zeroZ (a b : Fin L.order) (h : ¬ S a b) : Z a b = 0 := by
    apply SymPlGH.Bridge.qbarComplexEmbedding.injective
    rw [hγ, zero a b h, map_zero, Complex.ofReal_zero]
  refine ⟨Z, 1, one_pos, .supportClosure R hR S zeroZ ?_ ?_ ?_, fun a b => ?_⟩
  · intro a b h
    rw [hγ, Complex.ofReal_re]
    exact positive a b h
  · intro a b _
    rw [hγ, Complex.ofReal_re]
  · -- restriction to the support is a polynomial map
    let coordinate : {p : Fin L.order × Fin L.order // S p.1 p.2} →
        MvPolynomial (Fin L.order × Fin L.order) ℂ := fun p => MvPolynomial.X p.val
    have image := SymPlGH.polynomialTupleMap_closure_image coordinate _ ⟨_, member, rfl⟩
    refine SymPlGH.polynomialClosure_mono ?_ (by
      convert image using 1
      funext p
      simp only [SymPlGH.polynomialTupleMap, coordinate, MvPolynomial.eval_X]
      exact hγ _ _)
    rintro _ ⟨_, ⟨W, ⟨i, w, rfl⟩, rfl⟩, rfl⟩
    refine ⟨wordProduct R (i :: w), ⟨classNetworkValue_wordProduct R i w, fun a b => ?_⟩, ?_⟩
    · rw [← words i w a b]
      constructor
      · intro h e
        apply h
        apply SymPlGH.Bridge.qbarComplexEmbedding.injective
        rw [wordProduct_image R Bs readR, e, map_zero, Complex.ofReal_zero]
      · intro h e
        apply h
        have := wordProduct_image R Bs readR (i :: w) a b
        rw [e, map_zero] at this
        exact Complex.ofReal_injective this.symm
    · funext p
      simp [SymPlGH.polynomialTupleMap, coordinate, wordProduct_image R Bs readR]
  · rw [hγ, one_mul]

end SymPlGH.Hardness.Ordinary
