module

public import SymPlGH.Core.SuccessiveCarrierPassage

/-!
# Interchange for successive passages

Each of the four elementary crossings appears once in both
orders of assembling the rectangular array of passages.
The two resulting sums differ by the order of their finite
summation indices.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical

variable {U V X Y : Type*} [Fintype U] [Fintype V] [Fintype X] [Fintype Y]

omit [Fintype V] [Fintype X] [Fintype Y] in
/-- The forward word entry is the contraction of the
intermediate base label. -/
theorem successiveCarrierPassage_apply
    (left : Matrix (X × U) (U × X) ℂ) (right : Matrix (Y × U) (U × Y) ℂ)
    (x₁ : X) (y₁ : Y) (u₁ u₀ : U) (x₀ : X) (y₀ : Y) :
    successiveCarrierPassage left right ((x₁, y₁), u₁) (u₀, (x₀, y₀)) =
      ∑ h : U, left (x₁, h) (u₀, x₀) * right (y₁, u₁) (h, y₀) := by
  simp only [successiveCarrierPassage, successiveCablePassage, passageBlock, Matrix.mul_apply,
    Matrix.conjTranspose_apply, star_sum, star_mul, star_star]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

omit [Fintype U] [Fintype V] in
private theorem successiveCablePassage_apply
    (left : Matrix (X × U) (U × X) ℂ) (right : Matrix (X × V) (V × X) ℂ)
    (x₁ : X) (u₁ : U) (v₁ : V) (u₀ : U) (v₀ : V) (x₀ : X) :
    successiveCablePassage left right (x₁, (u₁, v₁)) ((u₀, v₀), x₀) =
      ∑ i : X, left (x₁, u₁) (u₀, i) * right (i, v₁) (v₀, x₀) :=
  rfl

/-- Cables can be concatenated before or after taking the
successive passage through two carriers. -/
theorem successiveCarrierPassage_successiveCablePassage
    (pU : Matrix (X × U) (U × X) ℂ) (pV : Matrix (X × V) (V × X) ℂ)
    (qU : Matrix (Y × U) (U × Y) ℂ) (qV : Matrix (Y × V) (V × Y) ℂ) :
    successiveCarrierPassage (successiveCablePassage pU pV) (successiveCablePassage qU qV) =
      successiveCablePassage (successiveCarrierPassage pU qU) (successiveCarrierPassage pV qV) := by
  ext ⟨⟨x₁, y₁⟩, u₁, v₁⟩ ⟨⟨u₀, v₀⟩, x₀, y₀⟩
  let A (h : U × V) (i : X × Y) := pU (x₁, h.1) (u₀, i.1)
  let B (h : U × V) (i : X × Y) := pV (i.1, h.2) (v₀, x₀)
  let C (h : U × V) (i : X × Y) := qU (y₁, u₁) (h.1, i.2)
  let D (h : U × V) (i : X × Y) := qV (i.2, v₁) (h.2, y₀)
  rw [successiveCarrierPassage_apply, successiveCablePassage_apply]
  calc
    _ = ∑ h : U × V, ∑ i : X × Y, A h i * B h i * (C h i * D h i) := by
      apply Finset.sum_congr rfl
      rintro ⟨h, k⟩ _
      simp only [successiveCablePassage_apply, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    _ = ∑ i : X × Y, ∑ h : U × V, A h i * B h i * (C h i * D h i) :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      rintro ⟨i, j⟩ _
      simp only [successiveCarrierPassage_apply, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro h _
      apply Finset.sum_congr rfl
      intro k _
      dsimp only [A, B, C, D]
      ac_rfl

end SymPlGH.CopyPartition
