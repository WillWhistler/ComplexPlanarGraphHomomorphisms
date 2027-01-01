module

public import SymPlGH.Paper.PartsPrinted
public import SymPlGH.Paper.IndexInsertable

/-!
# Lemma 35.2 in full

`lemma_35_2_printed_full`: parts (a) and (c) of Lemma 35.2, and part (b) for any factorisation
`H^γ(a, a') = Ω_{gg'}(X, X') U_g(k, g') U_{g'}(k', g)` of the Hadamard factor with the signs `γ`,
the indices labelled by triples `(g, X, k)`: for a sign function `γ'` of the pairs `(g, X)` the same
factorisation holds, with the same matrices `U_g`, for the signs `γ_a γ'(g, X)` and the matrices
`γ'(g, X) γ'(g', X') Ω_{gg'}(X, X')`, and the new matrices have entries of absolute value one,
orthogonal rows and the transpose relation if the old ones do.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.PartsPrinted

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Chart SymPlGH.TwoSorted PlanarHom
open SymPlGH.Paper.SignGauge
open scoped BigOperators ComplexConjugate Matrix

theorem star_of_sign {s : ℂ} (h : s = 1 ∨ s = -1) : star s = s := by
  rcases h with rfl | rfl <;> simp

/-- **Lemma 35.2(b), for any factorisation.** If the Hadamard factor with the signs `γ` factors as
`γ_a γ_{a'} H(a, a') = Ω_{gg'}(X, X') U_g(k, g') U_{g'}(k', g)` at the labels `a = (g, X, k)`, and
`γ'` is a sign function of the pairs `(g, X)`, then the same holds, with the same `U_g`, for the
signs `γ_a γ'(g, X)` (a vector of signs if `γ` is one) and the matrices
`γ'(g, X) γ'(g', X') Ω_{gg'}(X, X')`; these have entries of absolute value one, orthogonal rows,
the scalar Gram matrix `c • 1`, and the transpose relation `Ω_{g'g} = Ω_{gg'}ᵀ`, if the old ones
do. -/
theorem lemma_35_2_b_general {ι G X K : Type} [Fintype X] (H : ι → ι → ℂ) (γ : ι → ℂ)
    (pg : ι → G) (pX : ι → X) (pk : ι → K) (Ω : G → G → Matrix X X ℂ) (U : G → K → G → ℂ)
    (hfac : ∀ a a', γ a * γ a' * H a a' =
      Ω (pg a) (pg a') (pX a) (pX a') * U (pg a) (pk a) (pg a') * U (pg a') (pk a') (pg a))
    (γ' : G × X → ℂ) (hγ' : ∀ p, γ' p = 1 ∨ γ' p = -1) :
    (∀ a a', (γ a * γ' (pg a, pX a)) * (γ a' * γ' (pg a', pX a')) * H a a' =
      (fun g g' : G => Matrix.of fun Z Z' : X => γ' (g, Z) * γ' (g', Z') * Ω g g' Z Z')
          (pg a) (pg a') (pX a) (pX a') *
        U (pg a) (pk a) (pg a') * U (pg a') (pk a') (pg a)) ∧
    (IsSignVector γ → IsSignVector fun a => γ a * γ' (pg a, pX a)) ∧
    ((∀ g g' Z Z', ‖Ω g g' Z Z'‖ = 1) → ∀ g g' Z Z', ‖γ' (g, Z) * γ' (g', Z') * Ω g g' Z Z'‖ = 1) ∧
    ((∀ g g' (Z₁ Z₂ : X), Z₁ ≠ Z₂ → ∑ Z', Ω g g' Z₁ Z' * star (Ω g g' Z₂ Z') = 0) →
      ∀ g g' (Z₁ Z₂ : X), Z₁ ≠ Z₂ → ∑ Z', (γ' (g, Z₁) * γ' (g', Z') * Ω g g' Z₁ Z') *
        star (γ' (g, Z₂) * γ' (g', Z') * Ω g g' Z₂ Z') = 0) ∧
    (∀ (c : ℂ) g g', [DecidableEq X] → Ω g g' * (Ω g g')ᴴ = c • 1 →
      (Matrix.of fun Z Z' : X => γ' (g, Z) * γ' (g', Z') * Ω g g' Z Z') *
        (Matrix.of fun Z Z' : X => γ' (g, Z) * γ' (g', Z') * Ω g g' Z Z')ᴴ = c • 1) ∧
    ((∀ g g', Ω g' g = (Ω g g')ᵀ) → ∀ g g',
      (Matrix.of fun Z Z' : X => γ' (g', Z) * γ' (g, Z') * Ω g' g Z Z') =
        (Matrix.of fun Z Z' : X => γ' (g, Z) * γ' (g', Z') * Ω g g' Z Z')ᵀ) := by
  have gram : ∀ g g' (Z₁ Z₂ : X), ∑ Z', (γ' (g, Z₁) * γ' (g', Z') * Ω g g' Z₁ Z') *
      star (γ' (g, Z₂) * γ' (g', Z') * Ω g g' Z₂ Z') =
        γ' (g, Z₁) * γ' (g, Z₂) * ∑ Z', Ω g g' Z₁ Z' * star (Ω g g' Z₂ Z') := by
    intro g g' Z₁ Z₂
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Z' _ => ?_
    simp only [star_mul', star_of_sign (hγ' _)]
    have h := Chart.sign_mul_self (hγ' (g', Z'))
    linear_combination (γ' (g, Z₁) * γ' (g, Z₂) * Ω g g' Z₁ Z' * star (Ω g g' Z₂ Z')) * h
  refine ⟨fun a a' => ?_, fun hγ a => ?_, fun h g g' Z Z' => ?_, fun h g g' Z₁ Z₂ hZ => ?_,
    fun c g g' _ h => ?_, fun h g g' => ?_⟩
  · simp only [Matrix.of_apply]
    linear_combination (γ' (pg a, pX a) * γ' (pg a', pX a')) * hfac a a'
  · rcases hγ a with h1 | h1 <;> rcases hγ' (pg a, pX a) with h2 | h2 <;> simp [h1, h2]
  · rw [norm_mul, norm_mul, h]
    rcases hγ' (g, Z) with h1 | h1 <;> rcases hγ' (g', Z') with h2 | h2 <;> simp [h1, h2]
  · rw [gram, h g g' Z₁ Z₂ hZ, mul_zero]
  · ext Z₁ Z₂
    have hc := congrFun (congrFun h Z₁) Z₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul] at hc ⊢
    rw [gram, hc]
    split_ifs with hZ
    · subst hZ; rw [Chart.sign_mul_self (hγ' _), one_mul]
    · simp
  · ext Z Z'
    simp only [Matrix.of_apply, Matrix.transpose_apply]
    rw [h g g', Matrix.transpose_apply]
    ring

/-- **Lemma 35.2 (signs and renumberings), in full**, for a choice `L` with unit diagonal (its
period is even) and a vector of signs `γ` on the indices. (a) The matrix `H^γ` with the phases
`γ_{a_x} θ_x` is a choice with unit diagonal and the same even period; its moments are
`γ_a^d W_a(d)`; the even gadget values on indices, the insertable matrices, the limits of even
gadget values, the annihilator of every partition and the diamond of every matrix are the same for
the two choices (the insertable lists of matrices on indices, `IndexListInsertable`, and the
adjoinable class matrices), and so are the extremal pumps and their grids. (b) If the indices are
labelled by triples `(g, X, k)` and `H^γ(a, a') = Ω_{gg'}(X, X') U_g(k, g') U_{g'}(k', g)`, and
`γ'` is a sign function of the pairs `(g, X)`, then the same holds, with the same matrices `U_g`,
for the signs `γ_a γ'(g, X)` and the matrices `γ'(g, X) γ'(g', X') Ω_{gg'}(X, X')`; the new matrices have entries
of absolute value one, orthogonal rows and the transpose relation if the old ones do. (c) A
renumbering of the indices that preserves the classes of a matrix which is constant on them does not
change that matrix. -/
theorem lemma_35_2_printed_full {q : ℕ} {P : Presentation q} (L : OrdLift P)
    (hdiag : ∀ a, L.core a a = 1) {γ : Fin L.order → ℂ} (hγ : IsSignVector γ)
    (hH : L.core.IsHadamard) :
    -- (a)
    ((∀ a b, (signGaugeLift L γ hγ).core a b = γ a * γ b * L.core a b) ∧
      (∀ x, (signGaugeLift L γ hγ).rowPhase x = γ (L.rowClass x) * L.rowPhase x) ∧
      (signGaugeLift L γ hγ).rowClass = L.rowClass ∧
      (∀ a, (signGaugeLift L γ hγ).core a a = 1) ∧
      ((∀ x, (signGaugeLift L γ hγ).rowPhase x ^ L.period = 1) ∧
        ∀ a b : Fin L.order, (signGaugeLift L γ hγ).core a b ^ L.period = 1) ∧
      Even L.period ∧
      (∀ (d : ℕ) (a : Fin L.order), Hardness.Ordinary.classMoment (signGaugeLift L γ hγ) d a =
        γ a ^ d * Hardness.Ordinary.classMoment L d a) ∧
      (∀ {n : ℕ} {V E : Type} [Fintype V] [Fintype E] (G : PlanarHom.MultiGraph (Fin n ⊕ V) E),
        (∀ i, Even (G.degree (.inl i))) → ∀ a : Fin n → Fin L.order,
          ordinaryClassValue P.field.complexEmbedding (M := edge P) (signGaugeLift L γ hγ) G a =
            ordinaryClassValue P.field.complexEmbedding (M := edge P) L G a) ∧
      (∀ k l, Lib P (signGaugeLift L γ hγ) k l = Lib P L k l) ∧
      (∀ R : Matrix (Fin L.order) (Fin L.order) Qbar,
        ClassAdjoinable (signGaugeLift L γ hγ) R ↔ ClassAdjoinable L R) ∧
      (∀ M : Matrix (Fin L.order) (Fin L.order) ℝ,
        RealAdjoinable (signGaugeLift L γ hγ) M ↔ RealAdjoinable L M) ∧
      (∀ {k : ℕ} (Xs : Fin k → Matrix (Fin L.order) (Fin L.order) ℂ),
        IndexInsertable.IndexListInsertable (signGaugeLift L γ hγ) Xs ↔
          IndexInsertable.IndexListInsertable L Xs) ∧
      (∀ n, ApproxEven P (signGaugeLift L γ hγ) n = ApproxEven P L n) ∧
      (∀ (hH' : (signGaugeLift L γ hγ).core.IsHadamard) (X : Setoid (Fin L.order)),
        hadamardColumnDual (signGaugeLift L γ hγ).core hH' X = hadamardColumnDual L.core hH X) ∧
      (∀ X : Matrix (Fin L.order) (Fin L.order) ℝ,
        realDiam (signGaugeLift L γ hγ).core X = realDiam L.core X) ∧
      (∀ S : Matrix (Fin L.order) (Fin L.order) ℝ,
        realOppositeDiamond (signGaugeLift L γ hγ).core S = realOppositeDiamond L.core S) ∧
      (∀ X : Matrix (Fin L.order) (Fin L.order) ℝ,
        IsExtremalPump P (signGaugeLift L γ hγ) X ↔ IsExtremalPump P L X) ∧
      (∀ (hH' : (signGaugeLift L γ hγ).core.IsHadamard) (N : Matrix (Fin L.order) (Fin L.order) ℝ),
        Nonempty (SelectedSaturation (signGaugeLift L γ hγ).core hH' N) ↔
          Nonempty (SelectedSaturation L.core hH N))) ∧
    -- (b)
    (∀ {G X K : Type} [Fintype X] (pg : Fin L.order → G) (pX : Fin L.order → X)
      (pk : Fin L.order → K) (Ω : G → G → Matrix X X ℂ) (U : G → K → G → ℂ),
      (∀ a a', γ a * γ a' * L.core a a' =
        Ω (pg a) (pg a') (pX a) (pX a') * U (pg a) (pk a) (pg a') * U (pg a') (pk a') (pg a)) →
      ∀ (γ' : G × X → ℂ), (∀ p, γ' p = 1 ∨ γ' p = -1) →
      (∀ a a', (γ a * γ' (pg a, pX a)) * (γ a' * γ' (pg a', pX a')) * L.core a a' =
        (fun g g' : G => Matrix.of fun Z Z' : X => γ' (g, Z) * γ' (g', Z') * Ω g g' Z Z')
            (pg a) (pg a') (pX a) (pX a') *
          U (pg a) (pk a) (pg a') * U (pg a') (pk a') (pg a)) ∧
      IsSignVector (fun a => γ a * γ' (pg a, pX a)) ∧
      ((∀ g g' Z Z', ‖Ω g g' Z Z'‖ = 1) → ∀ g g' Z Z', ‖γ' (g, Z) * γ' (g', Z') * Ω g g' Z Z'‖ = 1) ∧
      ((∀ g g' (Z₁ Z₂ : X), Z₁ ≠ Z₂ → ∑ Z', Ω g g' Z₁ Z' * star (Ω g g' Z₂ Z') = 0) →
        ∀ g g' (Z₁ Z₂ : X), Z₁ ≠ Z₂ → ∑ Z', (γ' (g, Z₁) * γ' (g', Z') * Ω g g' Z₁ Z') *
          star (γ' (g, Z₂) * γ' (g', Z') * Ω g g' Z₂ Z') = 0) ∧
      (∀ (c : ℂ) g g', [DecidableEq X] → Ω g g' * (Ω g g')ᴴ = c • 1 →
        (Matrix.of fun Z Z' : X => γ' (g, Z) * γ' (g', Z') * Ω g g' Z Z') *
          (Matrix.of fun Z Z' : X => γ' (g, Z) * γ' (g', Z') * Ω g g' Z Z')ᴴ = c • 1) ∧
      ((∀ g g', Ω g' g = (Ω g g')ᵀ) → ∀ g g',
        (Matrix.of fun Z Z' : X => γ' (g', Z) * γ' (g, Z') * Ω g' g Z Z') =
          (Matrix.of fun Z Z' : X => γ' (g, Z) * γ' (g', Z') * Ω g g' Z Z')ᵀ)) ∧
    -- (c)
    (∀ {C R : Type} (S : Setoid C) (X : Matrix C C R),
      (∀ a a' b b', S.r a a' → S.r b b' → X a b = X a' b') → ∀ (τ : C ≃ C),
        (∀ a, S.r (τ a) a) → X.submatrix τ τ = X) := by
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩, -, hc⟩ :=
    lemma_35_2_printed_core L hdiag hγ hH
  refine ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, fun Xs => Iff.rfl, a12⟩,
    fun pg pX pk Ω U hfac γ' hγ' => ?_, hc⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := lemma_35_2_b_general L.core γ pg pX pk Ω U hfac γ' hγ'
  exact ⟨h1, h2 hγ, h3, h4, h5, h6⟩

/-- **Lemma 35.2 (signs and renumberings).** The printed statement: `lemma_35_2_printed_full`. -/
alias lemma_35_2_printed := lemma_35_2_printed_full

end SymPlGH.Paper.PartsPrinted
