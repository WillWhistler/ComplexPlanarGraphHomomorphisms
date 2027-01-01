module

public import SymPlGH.Paper.Section29PumpOffLines

/-!
# Lemma 29.10 (a pump is on none of the lines), as printed

All clauses of Lemma 29.10 at one summand: (i); (ii) at a summand `j`; and, at the same `j`,
two nonzero entries of different absolute values and neither form of Corollary 29.8.

* `pump_off_lines_full`: **Lemma 29.10**.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.PumpOffLines

open SymPlGH.Hardness.Sorted SymPlGH.Hardness.Sorted.Channel SymPlGH.FiniteType
open Matrix
open scoped ComplexConjugate Matrix BigOperators

variable {p e t : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : Matrix ι ι ℂ}

/-- **Lemma 29.10 (a pump is on none of them)**, as printed. Let `N` be a pump that has an
averaged pump (its nonzero diagonal entries equal to `ς = d`, its rows with diagonal entry `d`
of one sum), and suppose that for a bijection `lab` of the row indices with
`[p] × {0,1}^e × [a]` and a matrix `W` on bit vectors the averaged pump is `I_p ⊗ W ⊗ J_a`.
Then (i) the entry of `N` at `(j, s₁, u₁)`, `(j', s₂, u₂)` does not depend on `u₁, u₂`; (ii) there
are a summand `j`, bit vectors `s ≠ s'` and `0 < ϱ < 1` with the principal submatrix of `N_j` at
`s, s'` equal to `a² ς W(ϱ)`; and `N_j` has two nonzero entries of different absolute values and
is of neither form of Corollary 29.8. -/
theorem pump_off_lines_full (hK : K.IsHadamard) [Nonempty ι] (lab : ι ≃ Lab p e × Fin t)
    (N : Matrix ι ι ℝ) (hN : IsPump N) {d : ℝ} (hd0 : 0 < d) (hd : ∀ i, N i i = 0 ∨ N i i = d)
    {b : ℝ} (hrow : ∀ i, N i i = d → ∑ j, N i j = b)
    (W : (Fin e → Bool) → (Fin e → Bool) → ℝ) {c : ℝ} (hc : 0 < c)
    (hav : ∀ r r', (c : ℂ) * piMat hK ((d⁻¹ • N).map (↑)) r r' =
      if (lab r).1.1 = (lab r').1.1 then (W (lab r).1.2 (lab r').1.2 : ℂ) else 0) :
    (∀ r₁ r₂ r₁' r₂', (lab r₁).1 = (lab r₁').1 → (lab r₂).1 = (lab r₂').1 →
        N r₁ r₂ = N r₁' r₂') ∧
      ∃ (j : Fin p) (s s' : Fin e → Bool) (ρ : ℝ), s ≠ s' ∧ 0 < ρ ∧ ρ < 1 ∧
        readAt lab N j s s = (t : ℝ) ^ 2 * d ∧ readAt lab N j s' s' = (t : ℝ) ^ 2 * d ∧
        readAt lab N j s s' = (t : ℝ) ^ 2 * d * ρ ∧ readAt lab N j s' s = (t : ℝ) ^ 2 * d * ρ ∧
        readAt lab N j s s ≠ 0 ∧ readAt lab N j s s' ≠ 0 ∧
        |readAt lab N j s s| ≠ |readAt lab N j s s'| ∧
        ¬ ((∃ (c : ℂ) (β β' : Fin e → Bool), ∀ x y,
            (readAt lab N j x y : ℂ) = c * ∏ i, (chi (β i) (x i) * chi (β' i) (y i))) ∨
          (∃ (c : ℂ) (β σ : Fin e → Bool), ∀ x y,
            (readAt lab N j x y : ℂ) =
              c * ∏ i, (chi (β i) (x i) * (if y i = xor (x i) (σ i) then 1 else 0)))) := by
  obtain ⟨hi, j, s, s', ρ, hss, hρ0, hρ1, e1, e2, e3, e4, h1, h2, h3⟩ :=
    pump_off_lines_core hK lab N hN hd0 hd hrow W hc hav
  refine ⟨hi, j, s, s', ρ, hss, hρ0, hρ1, e1, e2, e3, e4, h1, h2, h3, fun hforms => h3 ?_⟩
  have := abs_eq_of_lines (fun x y => (readAt lab N j x y : ℂ)) hforms s s s s'
    (by exact_mod_cast h1) (by exact_mod_cast h2)
  simpa [Complex.norm_real] using this

/-- **Lemma 29.10 (a pump is on none of them).** The printed statement: `pump_off_lines_full`. -/
alias pump_off_lines := pump_off_lines_full

end SymPlGH.Paper.PumpOffLines
