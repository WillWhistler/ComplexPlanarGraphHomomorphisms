module

public import SymPlGH.Hardness.Sorted.ThreadCompress

/-!
# One bit of the threaded value, for any product (Lemma 29.6)

Lemma 29.6 of the paper: let the couplings lie strictly between `0` and `1`, let `T` and
`C G ≠ 0` satisfy the two clauses of one of the cases of Theorem 29.2, and let `T` be a product
`T(x₁, …, x₄) = ∏_i T_i(x_{1,i}, …, x_{4,i})` of functions `T_i` of four bits; nothing is asked
of the factors. Then for each bit `i` there are a function `h_i` of two bits and a number
`ν_i ≠ 0` with `T_i(x, t, y, b) = h_i(x, y) ν_i^{x+t} [t = b]` (interleaved) or
`T_i(x, t, t', y) = h_i(x, y) ν_i^{x+t} [t' = t + x + y]` (nested), and
`∏_i h_i(x_i, y_i) = C G(x, y)`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.OneBit

open SymPlGH.Hardness.Sorted SymPlGH.Hardness.Sorted.Thread
open scoped BigOperators

variable {e : ℕ}

/-- **Lemma 29.6, interleaved case.** -/
theorem oneBit_cross {ρ : Fin e → ℝ} (hρ : ∀ t, 0 < ρ t ∧ ρ t < 1)
    {T : (Fin e → Bool) → (Fin e → Bool) → (Fin e → Bool) → (Fin e → Bool) → ℂ} {C : ℂ}
    {G : (Fin e → Bool) → (Fin e → Bool) → ℂ} (hI : CrossIdentity (logWeight ρ) T C G)
    (hC : C ≠ 0) (hG : ∃ x y, G x y ≠ 0) (tt : Fin e → Bool → Bool → Bool → Bool → ℂ)
    (hprod : ∀ x t y b, T x t y b = ∏ i, tt i (x i) (t i) (y i) (b i)) :
    ∃ (h : Fin e → Bool → Bool → ℂ) (ν : Fin e → ℂ), (∀ i, ν i ≠ 0) ∧
      (∀ i x t y b, tt i x t y b =
        h i x y * ν i ^ (if xor x t then 1 else 0) * (if t = b then 1 else 0)) ∧
      ∀ x y, ∏ i, h i (x i) (y i) = C * G x y := by
  obtain ⟨TS, -⟩ := threadedSlices_cross hI tt hprod hC hG
  have hw : ∀ i, logWeight ρ i ≠ 0 := logWeight_ne_zero hρ
  obtain ⟨ω, hω, hr⟩ := TS.exists_ratio
  refine ⟨fun i x y => tt i x x y x, ω, hω, fun i x t y b => ?_, fun x y => ?_⟩
  · obtain ⟨h01, h10⟩ := TS.mixed_eq_zero hw i
    have a1 := h01 x y
    have a2 := h10 x y
    have a3 := hr i x y
    beta_reduce at a1 a2 a3
    cases x <;> cases t <;> cases b <;> simp_all <;> ring
  · have := TS.pure_zero x y
    simpa using this

/-- **Lemma 29.6, nested case.** -/
theorem oneBit_par {ρ : Fin e → ℝ} (hρ : ∀ t, 0 < ρ t ∧ ρ t < 1)
    {T : (Fin e → Bool) → (Fin e → Bool) → (Fin e → Bool) → (Fin e → Bool) → ℂ} {C : ℂ}
    {G : (Fin e → Bool) → (Fin e → Bool) → ℂ} (hI : ParIdentity (logWeight ρ) T C G)
    (hC : C ≠ 0) (hG : ∃ x y, G x y ≠ 0) (tt : Fin e → Bool → Bool → Bool → Bool → ℂ)
    (hprod : ∀ x t t' y, T x t t' y = ∏ i, tt i (x i) (t i) (t' i) (y i)) :
    ∃ (h : Fin e → Bool → Bool → ℂ) (ν : Fin e → ℂ), (∀ i, ν i ≠ 0) ∧
      (∀ i x t t' y, tt i x t t' y =
        h i x y * ν i ^ (if xor x t then 1 else 0) *
          (if t' = xor (xor t x) y then 1 else 0)) ∧
      ∀ x y, ∏ i, h i (x i) (y i) = C * G x y := by
  obtain ⟨TS, -⟩ := threadedSlices_par hI tt hprod hC hG
  have hw : ∀ i, logWeight ρ i ≠ 0 := logWeight_ne_zero hρ
  obtain ⟨ω, hω, hr⟩ := TS.exists_ratio
  refine ⟨fun i x y => tt i x x y y, ω, hω, fun i x t t' y => ?_, fun x y => ?_⟩
  · obtain ⟨h01, h10⟩ := TS.mixed_eq_zero hw i
    have a1 := h01 x y
    have a2 := h10 x y
    have a3 := hr i x y
    beta_reduce at a1 a2 a3
    cases x <;> cases t <;> cases t' <;> cases y <;> simp_all <;> ring
  · have := TS.pure_zero x y
    simpa using this

end SymPlGH.Paper.OneBit
