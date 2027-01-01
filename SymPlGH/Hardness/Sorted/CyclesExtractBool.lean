module

public import SymPlGH.Hardness.Sorted.CyclesSlices

/-!
# Boolean tensors with a prescribed Walsh transform

The Boolean tensor `invWalsh1 n φ` on `n` legs has unnormalized Walsh
transform `φ` (`walshL_invWalsh1`): the Boolean network of Lemma 27.12
carries these tensors at its constraints.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles

open PlanarHom.Boolean (Cube)
open scoped BigOperators Classical

/-- The support of a Boolean labelling of legs. -/
def bitSupport {n : ℕ} (β : Fin n → Cube 1) : Finset (Fin n) :=
  Finset.univ.filter fun k => β k 0 = true

/-- **The Boolean tensor with Walsh transform `φ`.** -/
def invWalsh1 (n : ℕ) (φ : Finset (Fin n) → ℂ) : Tensor 1 := fun l =>
  if h : l.length = n then
    ((2 : ℂ) ^ n)⁻¹ * ∑ β : Fin n → Cube 1, φ (bitSupport β) *
      ∏ k : Fin n, chr (β k) (l.get ⟨k.val, by rw [h]; exact k.isLt⟩)
  else 0

/-- The Boolean tensor with Walsh transform `φ` is the normalized inverse Walsh sum of `φ`. -/
theorem invWalsh1_ofFn {n : ℕ} (φ : Finset (Fin n) → ℂ) (x : Fin n → Cube 1) :
    invWalsh1 n φ (List.ofFn x) =
      ((2 : ℂ) ^ n)⁻¹ * ∑ β : Fin n → Cube 1, φ (bitSupport β) * ∏ k : Fin n, chr (β k) (x k) := by
  simp [invWalsh1]

/-- **The Walsh transform of `invWalsh1 n φ` is `φ`.** -/
theorem walshL_invWalsh1 {n : ℕ} (φ : Finset (Fin n) → ℂ) (β : Fin n → Cube 1) :
    walshL (List.ofFn β) (invWalsh1 n φ) = φ (bitSupport β) := by
  rw [walshL_ofFn, walsh]
  simp only [invWalsh1_ofFn]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single β]
  · have : ∀ x : Fin n → Cube 1, ((2 : ℂ) ^ n)⁻¹ * (φ (bitSupport β) * ∏ k, chr (β k) (x k)) *
        ∏ j, chr (β j) (x j) =
        ((2 : ℂ) ^ n)⁻¹ * φ (bitSupport β) * ∏ k, (chr (β k) (x k) * chr (β k) (x k)) := by
      intro x
      rw [Finset.prod_mul_distrib]
      ring
    simp_rw [this, ← Finset.mul_sum]
    rw [← Fintype.prod_sum (fun (k : Fin n) (y : Cube 1) => chr (β k) y * chr (β k) y)]
    simp_rw [sum_chr_mul_chr, ite_true]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one]
    field_simp
  · intro γ _ hγ
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hγ
    have : ∀ x : Fin n → Cube 1, ((2 : ℂ) ^ n)⁻¹ * (φ (bitSupport γ) * ∏ k, chr (γ k) (x k)) *
        ∏ j, chr (β j) (x j) =
        ((2 : ℂ) ^ n)⁻¹ * φ (bitSupport γ) * ∏ k, (chr (γ k) (x k) * chr (β k) (x k)) := by
      intro x
      rw [Finset.prod_mul_distrib]
      ring
    simp_rw [this, ← Finset.mul_sum]
    rw [← Fintype.prod_sum (fun (k : Fin n) (y : Cube 1) => chr (γ k) y * chr (β k) y)]
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (by rw [sum_chr_mul_chr]; simp [hk]), mul_zero]
  · simp

end SymPlGH.Hardness.Sorted.Cycles
