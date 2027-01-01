module

public import SymPlGH.Evaluation.Odd.Codes.CoordMidSupportUnit

/-!
# The unpassed action of a column supported at one pin, with the second leg at its unit (Lemma 15.17)

Lemma 15.17 (the first position map: a vector of the centre on the first host letter beside
the unit of the second; the projections of the distinct points sum to `I` on `Y_(ij)`).

When the coordinates split as `e w = ((t, a), b)` and act as `δ_(t t₀) R_a ⊗ L_b`, a column `c` of the code whose
reading at the coordinates of the cut pin is a sum over the pins of products `Σ_s u₁ₛ(a) u₂ₛ(b)` acts, through the
inclusion `i` of the code into the coordinates and before the passage, by `(Σ_a u₁ₜ₀(a) R_a) ⊗ 1`, once the left leg
kills the second factors at the other pins and is the identity at `u₂ₜ₀` (`coordMid_column_of_support_sum`). This is
the free-input form of `coordMidSlice_unit_of_support_sum`: the first factor is left free.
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

/-- **A column read at the cut pin as a sum of products over the pins acts by its first leg beside the identity**
(Lemma 15.17): `Σ_y c_y Σ_w i(w, y) A_w = (Σ_a u₁ₜ₀(a) R_a) ⊗ 1`. -/
theorem coordMid_column_of_support_sum (i : Matrix W H ℂ) (e : W ≃ (P × A₁) × A₂) (t₀ : P)
    (R : A₁ → Matrix Y₁ Y₁ ℂ) (L : A₂ → Matrix Y₂ Y₂ ℂ) (A : W → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ)
    (hA : ∀ w, A w = if (e w).1.1 = t₀ then R (e w).1.2 ⊗ₖ L (e w).2 else 0) (c : H → ℂ) (u₁ : P → A₁ → ℂ)
    (u₂ : P → A₂ → ℂ) (hu : ∀ a b, ∑ y, i (e.symm ((t₀, a), b)) y * c y = ∑ s, u₁ s a * u₂ s b)
    (hL₀ : ∀ s, s ≠ t₀ → ∑ b, u₂ s b • L b = 0) (hL : ∑ b, u₂ t₀ b • L b = 1) :
    ∑ y, c y • ∑ w, i w y • A w = (∑ a, u₁ t₀ a • R a) ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ) := by
  have s1 : ∑ y, c y • ∑ w, i w y • A w = ∑ w, (∑ y, c y * i w y) • A w := by
    simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  rw [s1, ← Equiv.sum_comp e.symm]
  simp only [hA, Equiv.apply_symm_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single t₀ (fun t _ ht => Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
    simp [ht]) (fun h => absurd (Finset.mem_univ t₀) h)]
  simp only [ite_true]
  have e2 : ∀ a b, (∑ y, c y * i (e.symm ((t₀, a), b)) y) = ∑ s, u₁ s a * u₂ s b := fun a b => by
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
    (fun h => absurd (Finset.mem_univ t₀) h), hL]

end SymPlGH.Evaluation.Odd.Codes
