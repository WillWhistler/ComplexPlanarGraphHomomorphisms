module

public import SymPlGH.Evaluation.Odd.Codes.CoordMidSlices

/-!
# The unit law of the slices of an action supported at one pin (Lemma 15.17)

Lemma 15.17 (the
unit `ι ⊗ ι` of `J`).

When the coordinates split as `e w = ((t, a), b)` and act as `δ_(t t₀) R̂_a ⊗ L_b`, the slices sum to the identity
under the unit as soon as the passage passes the unit literally, the unit read at the coordinates of the cut pin `t₀`
is a product `u(a) u₂(b)`, and the legs are the identity at `u` and `u₂` (`coordMidSlice_unit_of_support`). The unit
at the other pins is not used.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

variable {W H P A₁ A₂ Y₁ Y₂ : Type} [Fintype W] [DecidableEq W] [Fintype H] [DecidableEq H] [Fintype P]
  [DecidableEq P] [Fintype A₁] [DecidableEq A₁] [Fintype A₂] [DecidableEq A₂] [Fintype Y₁] [DecidableEq Y₁]
  [Fintype Y₂] [DecidableEq Y₂]

/-- **The unit law for a unit read as a sum of products over the pins** (Lemma 15.17): the unit read at the cut
pin is `Σ_s u₁ₛ(a) u₂ₛ(b)`, the left leg kills the units `u₂ₛ` of the pins `s ≠ t₀`, and the legs are the identity at
`u₁ₜ₀`, `u₂ₜ₀`. -/
theorem coordMidSlice_unit_of_support_sum (p : Matrix (Y₁ × H) (H × Y₁) ℂ) (i : Matrix W H ℂ)
    (e : W ≃ (P × A₁) × A₂) (t₀ : P) (R : A₁ → Matrix Y₁ Y₁ ℂ) (L : A₂ → Matrix Y₂ Y₂ ℂ)
    (A : W → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ)
    (hA : ∀ w, A w = if (e w).1.1 = t₀ then R (e w).1.2 ⊗ₖ L (e w).2 else 0) (η : H → ℂ) (u₁ : P → A₁ → ℂ)
    (u₂ : P → A₂ → ℂ) (hp : ∀ y, ∑ h, η h • passageBlock p y h = η y • (1 : Matrix Y₁ Y₁ ℂ))
    (hu : ∀ a b, ∑ y, i (e.symm ((t₀, a), b)) y * η y = ∑ s, u₁ s a * u₂ s b)
    (hL₀ : ∀ s, s ≠ t₀ → ∑ b, u₂ s b • L b = 0)
    (hR : ∑ a, u₁ t₀ a • R a = 1) (hL : ∑ b, u₂ t₀ b • L b = 1) :
    ∑ h, η h • coordMidSlice p i A h = 1 := by
  have hk : ∀ y, ∑ h, η h • (passageBlock p y h ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) = η y • (1 : Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ) :=
    fun y => by
      rw [show ∑ h, η h • (passageBlock p y h ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) =
          (∑ h, η h • passageBlock p y h) ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ) by
        rw [sum_kronecker_coordMid]
        exact Finset.sum_congr rfl fun h _ => (Matrix.smul_kronecker _ _ _).symm,
        hp y, Matrix.smul_kronecker, Matrix.one_kronecker_one]
  have s1 : ∑ h, η h • coordMidSlice p i A h = ∑ w, (∑ y, η y * i w y) • A w := by
    unfold coordMidSlice
    calc ∑ h, η h • ∑ y, (∑ w, i w y • A w) * (passageBlock p y h ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))
        = ∑ y, (∑ w, i w y • A w) * ∑ h, η h • (passageBlock p y h ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) := by
          simp only [Finset.smul_sum, Finset.mul_sum, Matrix.mul_smul]
          exact Finset.sum_comm
      _ = ∑ y, η y • ∑ w, i w y • A w := by
          simp only [hk, Matrix.mul_smul, Matrix.mul_one]
      _ = ∑ w, (∑ y, η y * i w y) • A w := by
          simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
          exact Finset.sum_comm
  rw [s1, ← Equiv.sum_comp e.symm]
  simp only [hA, Equiv.apply_symm_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single t₀ (fun t _ ht => Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
    simp [ht]) (fun h => absurd (Finset.mem_univ t₀) h)]
  simp only [ite_true]
  have e2 : ∀ a b, (∑ y, η y * i (e.symm ((t₀, a), b)) y) = ∑ s, u₁ s a * u₂ s b := fun a b => by
    rw [← hu a b]
    exact Finset.sum_congr rfl fun y _ => mul_comm _ _
  simp only [e2, Finset.sum_smul]
  have e3 : ∀ s, ∑ a, ∑ b, (u₁ s a * u₂ s b) • (R a ⊗ₖ L b) = (∑ a, u₁ s a • R a) ⊗ₖ (∑ b, u₂ s b • L b) := by
    intro s
    rw [sum_kronecker_coordMid]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show (u₁ s a • R a) ⊗ₖ (∑ b, u₂ s b • L b) = ∑ b, (u₁ s a • R a) ⊗ₖ (u₂ s b • L b) by
      ext ⟨x, z⟩ ⟨y, w⟩
      simp only [kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
  have e4 : ∑ a, ∑ b, ∑ s, (u₁ s a * u₂ s b) • (R a ⊗ₖ L b) =
      ∑ s, (∑ a, u₁ s a • R a) ⊗ₖ (∑ b, u₂ s b • L b) := by
    refine ((Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm).trans ?_
    exact Finset.sum_congr rfl fun s _ => e3 s
  rw [e4, Finset.sum_eq_single t₀ (fun s _ hs => by rw [hL₀ s hs, Matrix.kronecker_zero])
    (fun h => absurd (Finset.mem_univ t₀) h), hR, hL, Matrix.one_kronecker_one]

end SymPlGH.Evaluation.Odd.Codes
