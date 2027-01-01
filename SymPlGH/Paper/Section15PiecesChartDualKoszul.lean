module

public import SymPlGH.Paper.Section15Lemma1575KoszulGlue

/-!
# The trace multiplier under a graded tensor product

The two raw units multiply by the ordinary tensor formula. In the pairing
with an even vector their duals contribute the product of the trace factors.
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
set_option autoImplicit false

/-- Dualizing a scalar multiple conjugates the multiplier in the first argument. -/
theorem chart_dual_dot {Y : Type} [Fintype Y] (D : ℂ) (u c : Y → ℂ) :
    star (star D • u) ⬝ᵥ c = D * (star u ⬝ᵥ c) := by
  simp [dotProduct, Finset.mul_sum, mul_left_comm, mul_comm]

private theorem chart_dual_isHomV {Y : Type} [Fintype Y] [DecidableEq Y]
    {p : Y → ZMod 2} {u : Y → ℂ} (D : ℂ) (hu : IsHomV p 0 u) :
    IsHomV p 0 (star D • u) := by
  unfold IsHomV at *
  rw [Matrix.mulVec_smul, hu, smul_comm]

variable {X₁ X₂ X S₁ S₂ : Type} [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂]
  [Fintype X] [DecidableEq X] [Fintype S₁] [DecidableEq S₁] [Fintype S₂] [DecidableEq S₂]

/-- For the Koszul reading on the even subspace the two arbitrary trace
multipliers multiply, with the raw tensor of the two units unchanged. -/
theorem chart_dual_koszul (sp : X ≃ X₁ × X₂) (p₁ : X₁ → ZMod 2) (p₂ : X₂ → ZMod 2)
    (q₁ : S₁ → ZMod 2) (q₂ : S₂ → ZMod 2) (D₁ D₂ : ℂ)
    {Ξ₁ : (X₁ → ℂ) →ₗ[ℂ] Matrix S₁ S₁ ℂ} {Ξ₂ : (X₂ → ℂ) →ₗ[ℂ] Matrix S₂ S₂ ℂ}
    {V₁ : Submodule ℂ (X₁ → ℂ)} {V₂ : Submodule ℂ (X₂ → ℂ)} {u₁ : X₁ → ℂ} {u₂ : X₂ → ℂ}
    (hu₁ : IsHomV p₁ 0 u₁) (hu₂ : IsHomV p₂ 0 u₂)
    (hp₂ : ∀ c, Ξ₂ (parityOpS p₂ *ᵥ c) = parityOpS q₂ * Ξ₂ c * parityOpS q₂)
    (hev₁ : ∀ c ∈ V₁, evV p₁ c ∈ V₁) (hev₂ : ∀ c ∈ V₂, evV p₂ c ∈ V₂)
    (hN₁ : ∀ c ∈ V₁, parityOpS p₁ *ᵥ c = c → D₁ * (star u₁ ⬝ᵥ c) = Matrix.trace (Ξ₁ c))
    (hN₂ : ∀ c ∈ V₂, parityOpS p₂ *ᵥ c = c → D₂ * (star u₂ ⬝ᵥ c) = Matrix.trace (Ξ₂ c)) :
    ∀ c ∈ tensSpan sp V₁ V₂, parityOpS (fun x => p₁ (sp x).1 + p₂ (sp x).2) *ᵥ c = c →
      (D₁ * D₂) * (star (tensV sp u₁ u₂) ⬝ᵥ c) = Matrix.trace (koszulRead sp p₂ q₁ Ξ₁ Ξ₂ c) := by
  have ht : tensV sp (star D₁ • u₁) (star D₂ • u₂) = star (D₁ * D₂) • tensV sp u₁ u₂ := by
    funext x
    simp only [tensV, Pi.smul_apply, smul_eq_mul, star_mul]
    ring
  intro c hc he
  have h := koszulRead_unit_trace sp p₁ p₂ q₁ q₂ (Ξ₁ := Ξ₁)
    (chart_dual_isHomV D₁ hu₁) (chart_dual_isHomV D₂ hu₂) hp₂ hev₁ hev₂
    (fun x hx hxe => (chart_dual_dot D₁ u₁ x).trans (hN₁ x hx hxe))
    (fun y hy hye => (chart_dual_dot D₂ u₂ y).trans (hN₂ y hy hye)) c hc he
  rwa [ht, chart_dual_dot] at h

end SymPlGH.Paper.Section15Steps
