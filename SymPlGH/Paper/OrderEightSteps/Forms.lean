module

public import SymPlGH.Paper.OrderEightSteps.Base

/-!
# Phases of the cores of order eight without twins, as polynomials over `𝔽₂`

For the cores `R`, `Z` and `E_j` the colour `σ x`, `x : Fin 8`, has the label
`x = x₀ + 2 x₁ + 4 x₂`, and its phase is written `θ x = i ^ ω(x) (-1) ^ σ(x)` with bits `ω(x)`,
`σ(x)` (`phaseOf`). The forms (Za), (Zb), (Zc) of Lemma 50.30 and (PE) of Lemma 50.31 are
statements on `θ` (`FormZa`, `FormZb`, `FormZc`, `FormE`), with `σ₀` a function of `x₀, x₁`; over
the bits `s = ω`, `t = σ` of `δ = s + 2 t` they are the finite tests `testZ` and `testE`, in which
`σ₀ = a x₀ + b x₁ + g x₀ x₁`.
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEightSteps

open SymPlGH.Paper.OrderEightFamily SymPlGH.Paper.OrderEight SymPlGH

/-- The bit `j` of the label `x`. -/
def xb (x : Fin 8) (j : ℕ) : ZMod 2 := ((x.val / 2 ^ j % 2 : ℕ) : ZMod 2)

/-- The phase `i ^ ω (-1) ^ σ` of the bits `ω, σ`. -/
noncomputable def phaseOf (w sg : ZMod 2) : ℂ := Complex.I ^ w.val * (-1 : ℂ) ^ sg.val

/-- The form (Za): `ω = α x₀ + β x₁`, `σ = x₀ x₂ + c x₂ + σ₀`. -/
def FormZa (θ : Fin 8 → ℂ) (α β c : ZMod 2) (σ₀ : ZMod 2 → ZMod 2 → ZMod 2) : Prop :=
  ∀ x, θ x = phaseOf (α * xb x 0 + β * xb x 1)
    (xb x 0 * xb x 2 + c * xb x 2 + σ₀ (xb x 0) (xb x 1))

/-- The form (Zb): `ω = x₀ x₁ + α x₀ + β x₁ + γ x₂`, `σ = x₁ x₂ + l x₀ x₂ + c x₂ + σ₀`. -/
def FormZb (θ : Fin 8 → ℂ) (α β γ l c : ZMod 2) (σ₀ : ZMod 2 → ZMod 2 → ZMod 2) : Prop :=
  ∀ x, θ x = phaseOf (xb x 0 * xb x 1 + α * xb x 0 + β * xb x 1 + γ * xb x 2)
    (xb x 1 * xb x 2 + l * xb x 0 * xb x 2 + c * xb x 2 + σ₀ (xb x 0) (xb x 1))

/-- The form (Zc): `ω = α x₀ + β x₁ + x₂`, `σ = l x₀ x₂ + c x₂ + σ₀`, the coefficient of `x₀ x₁`
in `σ₀`, `σ₀(00) + σ₀(10) + σ₀(01) + σ₀(11)`, being `1 + l β`. -/
def FormZc (θ : Fin 8 → ℂ) (α β l c : ZMod 2) (σ₀ : ZMod 2 → ZMod 2 → ZMod 2) : Prop :=
  σ₀ 0 0 + σ₀ 1 0 + σ₀ 0 1 + σ₀ 1 1 = 1 + l * β ∧
    ∀ x, θ x = phaseOf (α * xb x 0 + β * xb x 1 + xb x 2)
      (l * xb x 0 * xb x 2 + c * xb x 2 + σ₀ (xb x 0) (xb x 1))

/-- The form (PE): `ω = x₀ x₁ + α x₀ + β x₁`, `σ = x₀ x₂ + c x₂ + σ₀`. -/
def FormE (θ : Fin 8 → ℂ) (α β c : ZMod 2) (σ₀ : ZMod 2 → ZMod 2 → ZMod 2) : Prop :=
  ∀ x, θ x = phaseOf (xb x 0 * xb x 1 + α * xb x 0 + β * xb x 1)
    (xb x 0 * xb x 2 + c * xb x 2 + σ₀ (xb x 0) (xb x 1))

/-- `σ₀ = a x₀ + b x₁ + g x₀ x₁`. -/
def sigmaZero (a b g : ZMod 2) (u v : ZMod 2) : ZMod 2 := a * u + b * v + g * u * v

theorem sigmaZero_zero (a b g : ZMod 2) : sigmaZero a b g 0 0 = 0 := by simp [sigmaZero]

theorem sigmaZero_coeff (a b g : ZMod 2) :
    sigmaZero a b g 0 0 + sigmaZero a b g 1 0 + sigmaZero a b g 0 1 + sigmaZero a b g 1 1 = g := by
  revert a b g; decide

/-- The test of the forms (Za), (Zb), (Zc) on the bits `s = ω`, `t = σ`. -/
def testZ (s t : Fin 8 → ZMod 2) : Bool :=
  decide (∃ α β γ l c a b g : ZMod 2,
    (∀ x, s x = α * xb x 0 + β * xb x 1 ∧
      t x = xb x 0 * xb x 2 + c * xb x 2 + sigmaZero a b g (xb x 0) (xb x 1)) ∨
    (∀ x, s x = xb x 0 * xb x 1 + α * xb x 0 + β * xb x 1 + γ * xb x 2 ∧
      t x = xb x 1 * xb x 2 + l * xb x 0 * xb x 2 + c * xb x 2 + sigmaZero a b g (xb x 0) (xb x 1)) ∨
    (g = 1 + l * β ∧ ∀ x, s x = α * xb x 0 + β * xb x 1 + xb x 2 ∧
      t x = l * xb x 0 * xb x 2 + c * xb x 2 + sigmaZero a b g (xb x 0) (xb x 1)))

/-- The test of the form (PE) on the bits `s = ω`, `t = σ`. -/
def testE (s t : Fin 8 → ZMod 2) : Bool :=
  decide (∃ α β c a b g : ZMod 2, ∀ x, s x = xb x 0 * xb x 1 + α * xb x 0 + β * xb x 1 ∧
    t x = xb x 0 * xb x 2 + c * xb x 2 + sigmaZero a b g (xb x 0) (xb x 1))

theorem zmod2_two_cases (s : ZMod 2) : s = 0 ∨ s = 1 := by revert s; decide

theorem cpow_bits (a b : ZMod 2) : cpow (lift a + 2 * lift b) = phaseOf a b := by
  rcases zmod2_two_cases a with rfl | rfl <;> rcases zmod2_two_cases b with rfl | rfl
  · show Complex.I ^ 0 = Complex.I ^ 0 * (-1) ^ 0; simp
  · show Complex.I ^ 2 = Complex.I ^ 0 * (-1) ^ 1; simp
  · show Complex.I ^ 1 = Complex.I ^ 1 * (-1) ^ 0; simp
  · show Complex.I ^ 3 = Complex.I ^ 1 * (-1) ^ 1; simp [pow_succ]

theorem cpow_deltaOf (s t : Fin 8 → ZMod 2) (x : Fin 8) :
    cpow (deltaOf s t x) = phaseOf (s x) (t x) := cpow_bits _ _

theorem formZ_of_test {θ : Fin 8 → ℂ} {s t : Fin 8 → ZMod 2}
    (hθ : ∀ x, θ x = cpow (deltaOf s t x)) (h : testZ s t = true) :
    ∃ α β γ l c : ZMod 2, ∃ σ₀ : ZMod 2 → ZMod 2 → ZMod 2, σ₀ 0 0 = 0 ∧
      (FormZa θ α β c σ₀ ∨ FormZb θ α β γ l c σ₀ ∨ FormZc θ α β l c σ₀) := by
  simp only [testZ, decide_eq_true_eq] at h
  obtain ⟨α, β, γ, l, c, a, b, g, h | h | ⟨hg, h⟩⟩ := h
  · refine ⟨α, β, γ, l, c, sigmaZero a b g, sigmaZero_zero a b g, Or.inl fun x => ?_⟩
    rw [hθ, cpow_deltaOf, (h x).1, (h x).2]
  · refine ⟨α, β, γ, l, c, sigmaZero a b g, sigmaZero_zero a b g, Or.inr (Or.inl fun x => ?_)⟩
    rw [hθ, cpow_deltaOf, (h x).1, (h x).2]
  · refine ⟨α, β, γ, l, c, sigmaZero a b g, sigmaZero_zero a b g,
      Or.inr (Or.inr ⟨by rw [sigmaZero_coeff, hg], fun x => ?_⟩)⟩
    rw [hθ, cpow_deltaOf, (h x).1, (h x).2]

theorem formE_of_test {θ : Fin 8 → ℂ} {s t : Fin 8 → ZMod 2}
    (hθ : ∀ x, θ x = cpow (deltaOf s t x)) (h : testE s t = true) :
    ∃ α β c : ZMod 2, ∃ σ₀ : ZMod 2 → ZMod 2 → ZMod 2, σ₀ 0 0 = 0 ∧ FormE θ α β c σ₀ := by
  simp only [testE, decide_eq_true_eq] at h
  obtain ⟨α, β, c, a, b, g, h⟩ := h
  refine ⟨α, β, c, sigmaZero a b g, sigmaZero_zero a b g, fun x => ?_⟩
  rw [hθ, cpow_deltaOf, (h x).1, (h x).2]

end SymPlGH.Paper.OrderEightSteps
