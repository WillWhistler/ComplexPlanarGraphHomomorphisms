module

public import SymPlGH.Paper.PrintedFirstPFD2c
public import SymPlGH.Paper.Section28OppositeRule

/-!
# Lemmas 28.9 and 28.10 for every factorisation of Lemma 28.8

Lemma 28.8(ii) gives, for each class `γ` of columns, a function `U_γ` and a square matrix `V_γ` of
order `m / a`, all values of absolute value one, with `K((j,s,u),c) = U_γ(j,s,u) V_γ((j,s),c)` for
`c ∈ γ`, and with orthogonal rows and orthogonal columns. Lemmas 28.9 and 28.10 hold for every such
factorisation, under the hypothesis on the quotients: the matrix of eigenvalues `Λ_γ` is read from
the eigenvalues of the quotients `q_{cc'}`, which do not depend on `u` inside a class
(`ratioCubeOf`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.ColumnFactorisation

open Finset SymPlGH.Hardness.Sorted SymPlGH.Hardness.Sorted.Channel
open scoped ComplexConjugate BigOperators

variable {k e a : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {lab : ι ≃ Lab k e × Fin a}
  {ρ : Fin e → ℝ} {K : Matrix ι ι ℂ}

/-- A factorisation with the properties of Lemma 28.8(ii), under the hypothesis on the quotients,
together with the eigenvalues of the quotients inside each class. -/
def ratioCubeOf [Nonempty ι] (hfix : RatioDiagonal (cubeR lab ρ) K)
    {J : Type} [Fintype J] [DecidableEq J] (cls : ι → J) (U : ι → J → ℂ)
    (V : J → Lab k e → ι → ℂ)
    (hU : ∀ r j, conj (U r j) * U r j = 1)
    (hV : ∀ j i c, conj (V j i c) * V j i c = 1)
    (fact : ∀ r c, K r c = U r (cls c) * V (cls c) (lab r).1 c)
    (orow : ∀ j (i i' : Lab k e), ∑ c ∈ univ.filter (fun c => cls c = j),
      V j i c * conj (V j i' c) = if i = i' then ((k * 2 ^ e : ℕ) : ℂ) else 0)
    (ocol : ∀ j, ∀ c ∈ univ.filter (fun c => cls c = j),
      ∀ c' ∈ univ.filter (fun c => cls c = j),
      ∑ i, conj (V j i c) * V j i c' = if c = c' then ((k * 2 ^ e : ℕ) : ℂ) else 0) :
    RatioCube lab ρ K where
  J := J
  cls := cls
  U := U
  V := V
  U_unit := hU
  fact := fact
  data := by
    intro j
    classical
    obtain ⟨c₀⟩ := ‹Nonempty ι›
    have ha : 0 < a := (lab c₀).2.pos
    have hk : 0 < k := (lab c₀).1.1.pos
    let u₀ : Fin a := ⟨0, ha⟩
    choose Λ hΛ using hfix
    set C := univ.filter fun c => cls c = j with hC
    have sameC : ∀ {c}, c ∈ C → cls c = j := fun h => by simpa [hC] using h
    have hw : ∀ {c c'}, c ∈ C → c' ∈ C → ∀ r,
        w K c c' r = V j (lab r).1 c * conj (V j (lab r).1 c') := by
      intro c c' hc hc' r
      simp only [w]
      rw [fact r c, fact r c', sameC hc, sameC hc', map_mul]
      have := hU r j
      linear_combination (V j (lab r).1 c * conj (V j (lab r).1 c')) * this
    have hcard : C.card = k * 2 ^ e := by
      let i₀ : Lab k e := (lab c₀).1
      have h := orow j i₀ i₀
      simp only [↓reduceIte] at h
      have one : ∀ c ∈ C, V j i₀ c * conj (V j i₀ c) = 1 := fun c _ => by
        rw [mul_comm]; exact hV j i₀ c
      rw [Finset.sum_congr rfl one, Finset.sum_const, nsmul_eq_mul, mul_one] at h
      exact_mod_cast h
    refine ⟨Λ, ⟨hk, ha, fun i c => hV j i c, hcard, ocol j, orow j, ?_⟩⟩
    intro c hc c' hc' i
    have hflat : Flat lab (w K c c') := by
      intro r r' hr
      rw [hw hc hc' r, hw hc hc' r', hr]
    have h := congrFun (hΛ c c') (lab.symm (i, u₀))
    rw [cubeR_mulVec, Equiv.apply_symm_apply] at h
    simp only [Pi.smul_apply, smul_eq_mul] at h
    have hfs : ∀ b, fiberSum lab (w K c c') b = a * (V j b c * conj (V j b c')) := by
      intro b
      have := fiberSum_of_flat lab hflat (lab.symm (b, u₀))
      rw [Equiv.apply_symm_apply] at this
      rw [this, hw hc hc', Equiv.apply_symm_apply]
    rw [hw hc hc', Equiv.apply_symm_apply] at h
    simp_rw [hfs] at h
    rw [← h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring

/-- **Lemma 28.9 (the orthogonality rule)**, for every factorisation of Lemma 28.8(ii). Under the
hypothesis on the quotients for `I_p ⊗ W_κ ⊗ J_a`, let the columns be split into classes `cls`
and let `U`, `V` be any functions with values of absolute value one such that
`K((i,u),c) = U_γ(i,u) V_γ(i,c)` for `c ∈ γ = cls c`, where each `V_γ` is square of order `m / a`
with orthogonal rows and orthogonal columns. Then for each class `γ` there is a real symmetric
matrix `Λ_γ` indexed by `γ` such that, for all rows `i, i'` of `V_γ`,
`Λ_γ ρ_{γ,ii'} = (m / a) (I_p ⊗ W_κ)(i', i) ρ_{γ,ii'}`, with `ρ_{γ,ii'}(c) = V_γ(i,c) conj V_γ(i',c)`;
and consequently `∑_{c ∈ γ} ρ_{γ,i₁i₂}(c) ρ_{γ,i₃i₄}(c) = 0` whenever
`(I_p ⊗ W_κ)(i₂, i₁) ≠ (I_p ⊗ W_κ)(i₄, i₃)`. -/
theorem lemma_28_9_full :
    ∀ {k e a : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (lab : ι ≃ Lab k e × Fin a)
      (ρ : Fin e → ℝ) (K : Matrix ι ι ℂ), K.IsHadamard → ∀ [Nonempty ι],
      (∀ t, 0 < ρ t ∧ ρ t < 1) → RatioDiagonal (cubeR lab ρ) K →
      ∀ (J : Type) [Fintype J] [DecidableEq J] (cls : ι → J) (U : ι → J → ℂ)
        (V : J → Lab k e → ι → ℂ),
      (∀ r j, conj (U r j) * U r j = 1) → (∀ j i c, conj (V j i c) * V j i c = 1) →
      (∀ r c, K r c = U r (cls c) * V (cls c) (lab r).1 c) →
      (∀ j (i i' : Lab k e), ∑ c ∈ univ.filter (fun c => cls c = j),
        V j i c * conj (V j i' c) = if i = i' then ((k * 2 ^ e : ℕ) : ℂ) else 0) →
      (∀ j, ∀ c ∈ univ.filter (fun c => cls c = j), ∀ c' ∈ univ.filter (fun c => cls c = j),
        ∑ i, conj (V j i c) * V j i c' = if c = c' then ((k * 2 ^ e : ℕ) : ℂ) else 0) →
      ∀ j : J, ∃ Λ : ι → ι → ℂ,
        (∀ c ∈ univ.filter (fun c => cls c = j), ∀ c' ∈ univ.filter (fun c => cls c = j),
          conj (Λ c c') = Λ c c' ∧ Λ c' c = Λ c c') ∧
        (∀ (i i' : Lab k e), ∀ c ∈ univ.filter (fun c => cls c = j),
          ∑ c' ∈ univ.filter (fun c => cls c = j), Λ c c' * (V j i c' * conj (V j i' c')) =
            ((k * 2 ^ e : ℕ) : ℂ) * cubeT ρ i' i * (V j i c * conj (V j i' c))) ∧
        ∀ {i₁ i₂ i₃ i₄ : Lab k e}, cubeT ρ i₂ i₁ ≠ cubeT ρ i₄ i₃ →
          ∑ c ∈ univ.filter (fun c => cls c = j),
            V j i₁ c * conj (V j i₂ c) * V j i₃ c * conj (V j i₄ c) = 0 := by
  intro k e a ι _ _ lab ρ K hK _ hρ hfix J _ _ cls U V hU hV fact orow ocol j
  exact (PrintedFirstPFD2.lemma_28_9_printed_core lab ρ K hK hρ hfix).2
    (ratioCubeOf hfix cls U V hU hV fact orow ocol) j

/-- **Lemma 28.9 (the orthogonality rule).** The printed statement: `SymPlGH.Paper.ColumnFactorisation.lemma_28_9_full`. -/
alias _root_.SymPlGH.Paper.PrintedFirstPFD2.lemma_28_9_printed := SymPlGH.Paper.ColumnFactorisation.lemma_28_9_full

/-- **Lemma 28.10 (the opposite rule)**, for every factorisation of Lemma 28.8(ii). Under the
hypothesis on the quotients, with `U`, `V` as in Lemma 28.9, for every bit vector `δ` such that
`κ^δ` is taken once and every class `γ` of columns there are a function `ε_{γ,δ}` on the rows with
values of absolute value one and a sign `σ_{γ,δ}` on `γ` such that
`V_γ((j, s + δ), c) = ε_{γ,δ}(j, s) σ_{γ,δ}(c) V_γ((j, s), c)` for all rows and all `c ∈ γ`; in
particular, with `ε_γ = ε_{γ,1}` and `σ_γ = σ_{γ,1}`, `V_γ(i*, c) = ε_γ(i) σ_γ(c) V_γ(i, c)`. -/
theorem lemma_28_10_full :
    ∀ {k e a : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (lab : ι ≃ Lab k e × Fin a)
      (ρ : Fin e → ℝ) (K : Matrix ι ι ℂ), K.IsHadamard → ∀ [Nonempty ι],
      (∀ t, 0 < ρ t ∧ ρ t < 1) → RatioDiagonal (cubeR lab ρ) K →
      ∀ (J : Type) [Fintype J] [DecidableEq J] (cls : ι → J) (U : ι → J → ℂ)
        (V : J → Lab k e → ι → ℂ),
      (∀ r j, conj (U r j) * U r j = 1) → (∀ j i c, conj (V j i c) * V j i c = 1) →
      (∀ r c, K r c = U r (cls c) * V (cls c) (lab r).1 c) →
      (∀ j (i i' : Lab k e), ∑ c ∈ univ.filter (fun c => cls c = j),
        V j i c * conj (V j i' c) = if i = i' then ((k * 2 ^ e : ℕ) : ℂ) else 0) →
      (∀ j, ∀ c ∈ univ.filter (fun c => cls c = j), ∀ c' ∈ univ.filter (fun c => cls c = j),
        ∑ i, conj (V j i c) * V j i c' = if c = c' then ((k * 2 ^ e : ℕ) : ℂ) else 0) →
      (∀ δ : Fin e → Bool, ShiftRule.TakenOnce ρ δ → ∀ γ : J,
        ∃ ε : Lab k e → ℂ, (∀ i, conj (ε i) * ε i = 1) ∧ ∃ σ : ι → ℂ,
          (∀ c, cls c = γ → σ c = 1 ∨ σ c = -1) ∧
          ∀ i c, cls c = γ → V γ (ShiftRule.shift δ i) c = ε i * σ c * V γ i c) ∧
      (∀ γ : J,
        ∃ ε : Lab k e → ℂ, (∀ i, conj (ε i) * ε i = 1) ∧ ∃ σ : ι → ℂ,
          (∀ c, cls c = γ → σ c = 1 ∨ σ c = -1) ∧
          ∀ i c, cls c = γ → V γ (anti i) c = ε i * σ c * V γ i c) := by
  intro k e a ι _ _ lab ρ K _ _ hρ hfix J _ _ cls U V hU hV fact orow ocol
  exact ShiftRule.lemma_28_10_core (ratioCubeOf hfix cls U V hU hV fact orow ocol) hρ

/-- **Lemma 28.10 (the opposite rule).** The printed statement: `SymPlGH.Paper.ColumnFactorisation.lemma_28_10_full`. -/
alias _root_.SymPlGH.Paper.ShiftRule.lemma_28_10 := SymPlGH.Paper.ColumnFactorisation.lemma_28_10_full

end SymPlGH.Paper.ColumnFactorisation
