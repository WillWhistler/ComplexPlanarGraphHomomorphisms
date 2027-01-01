module

public import SymPlGH.Problem.Odd.OddDerivativeCubeSummation

/-!
# Quadratic support phases from a finite affine cube family

The exact signed corner sum provides the modulus read consumed by
finite-ray saturation. The scale includes the independent face
sums and the three positive and three negative private marks.
-/

@[expose] public section

namespace SymPlGH.TwoSorted.DerivativeCube

open SymPlGH.TwoSorted.StarCube (Corner)
open scoped Classical BigOperators ComplexConjugate

variable {A : Type*} [AddCommGroup A] [Fintype A]

/-- An actual finite-ray derivative cube with the affine corner
read certifies its marked support phase at the evaluator's
quadratic-coset interface. -/
theorem quadraticOnCoset_of_affineCubeNormRead {l r : ℕ} {P : Presentation l r}
    {R : ResiduePalette P} {word : Fin 2 → Bool}
    (G : ResidueBoundaryGadget R word) (embed : P.field.K →+* ℂ)
    (f : A → ℂ) (L : AddSubgroup A) (shift : A) (scalar : f shift ≠ 0)
    (off : ∀ v, v - shift ∉ L → f v = 0)
    (unit : ∀ h : L, ‖f (shift + h.val) / f shift‖ = 1)
    (pin : L → L → Fin 2 → Fin l ⊕ Fin r) (scale : ℝ) (scalePositive : 0 < scale)
    (read : ∀ a b : L, ‖embed (G.tensor (pin a b))‖ = scale *
      ‖∑ v : Corner → A, if v 0 = shift + a.val ∧ v 4 = shift + b.val ∧ FaceLaw v then
        signedCornerField f v else 0‖)
    (finite : (ResidueBoundaryGadget.rays R word).Finite)
    (powers : ∀ k : ℕ, ∃ H : ResidueBoundaryGadget R word,
      ∀ s, H.tensor s = G.tensor s ^ (k + 1)) :
    Nonempty (SymPlGH.Core.GroupCopyQuadraticOnCoset f) := by
  let w := SymPlGH.Core.groupCopyCirclePhase unit
  have onSupport (h : L) : f (shift + h.val) = f shift * (w h : ℂ) := by
    change _ = f shift * (f (shift + h.val) / f shift)
    exact (mul_div_cancel₀ _ scalar).symm
  let amplitude := scale * (‖f shift‖ * ‖f shift‖)^3
  have positive : 0 < amplitude := mul_pos scalePositive
    (pow_pos (mul_pos (norm_pos_iff.mpr scalar) (norm_pos_iff.mpr scalar)) 3)
  have absRead (c x : L) : ‖embed (G.tensor (pin x (x+c)))‖ =
      amplitude * ‖derivativeCubeSum w c x‖ := by
    rw [read,sum_signedCornerField_eq_derivativeCube f L shift (f shift) w off onSupport]
    simp [amplitude,add_sub_cancel_left,norm_pow,mul_assoc]
  exact quadraticOnCoset_of_derivativeCubeSaturation L shift scalar off unit
    (derivativeCubeSaturation_of_finite_rays G embed w pin amplitude positive absRead finite powers)

end SymPlGH.TwoSorted.DerivativeCube
