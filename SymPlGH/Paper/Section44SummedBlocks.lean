module

public import SymPlGH.Decision.Spaces.Pair.OrthSumAlphabet

/-!
# Summed comparisons over the components (Theorem 44.4, Step 2; (VB3))

Let the remainders `R i` and the letters `D a` be orthogonal sums over finitely many components
`j` of remainders `R_j i` and letters `D_j a`, with no products between two distinct components.
Suppose that at a pair of remainders `(i, l)` every component has an isometric column of `m` maps
`F j t : R_j i ⊗ R_j l ⟶ R_j r_t ⊗ D_j^{V_t}` **with the same targets `(r_t, V_t)` in every
component** (the targets do not depend on the component). Then the sums over the components

  `S t = Σ_j (π_j ⊗ ι_j†) ≫ F j t ≫ (ι_j ⊗ ι_j)`

form an isometric column of `m` maps of the sum (`summedBlocks_isometric`): in `S t ≫ S t†` the
terms of two distinct components vanish, because the inclusions of the summands `j` and `k` of the
target remainder are orthogonal. So the comparisons of the sum have exactly `m` terms in all, not
`m` per component; with the common reduction of the corners, `m = 2^{|zs|} ≤ 2^g`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening SymPlGH.Tensor.Symmetry SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Sharp
open SymPlGH.Decision.Spaces.Fibres

universe u v

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [Preadditive K] [Linear ℂ K]
  [MonoidalPreadditive K] [MonoidalLinear ℂ K] {dK : MonoidalDagger K}

section Summed

variable {κ Λ : Type} {n : ℕ} {R : κ → K} {D : Λ → K} {Rj : Fin n → κ → K} {Dj : Fin n → Λ → K}
  (OR : ∀ i, OrthDecomp dK (R i) n (fun j => Rj j i)) (OD : ∀ a, OrthDecomp dK (D a) n (fun j => Dj j a))

/-- **The summed comparison** at a common target `(r, V)`: the comparisons of the components,
each between the projections onto its summands and the inclusions of its summands, summed. -/
def summedBlock (i : Option κ) (l : κ) (r : κ) (V : Word Λ)
    (F : ∀ j, rem (Rj j) i ⊗ Rj j l ⟶ Rj j r ⊗ real (Dj j) V) : rem R i ⊗ R l ⟶ R r ⊗ real D V :=
  ∑ j, (sumRemπ OR j i ⊗ₘ dK.adjoint ((OR l).ι j)) ≫ F j ≫ ((OR r).ι j ⊗ₘ sumRealι OD j V)

theorem summedBlock_iso (i : Option κ) (l : κ) (r : κ) (V : Word Λ)
    (F : ∀ j, rem (Rj j) i ⊗ Rj j l ⟶ Rj j r ⊗ real (Dj j) V) :
    summedBlock OR OD i l r V F ≫ dK.adjoint (summedBlock OR OD i l r V F) =
      ∑ j, (sumRemπ OR j i ⊗ₘ dK.adjoint ((OR l).ι j)) ≫ (F j ≫ dK.adjoint (F j)) ≫
        (sumRemι OR j i ⊗ₘ (OR l).ι j) := by
  unfold summedBlock
  rw [map_sum, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Preadditive.comp_sum, Finset.sum_eq_single j]
  · rw [dK.adjoint_comp, dK.adjoint_comp, adjoint_tensorHom', adjoint_tensorHom', sumRemπ_adjoint,
      dK.adjoint_adjoint]
    simp only [Category.assoc]
    rw [← Category.assoc ((OR r).ι j ⊗ₘ sumRealι OD j V), tensorHom_comp_tensorHom, (OR r).iso,
      sumRealι_iso, id_tensorHom_id, Category.id_comp]
  · intro k _ hk
    rw [dK.adjoint_comp, dK.adjoint_comp, adjoint_tensorHom', adjoint_tensorHom']
    simp only [Category.assoc]
    rw [← Category.assoc ((OR r).ι j ⊗ₘ sumRealι OD j V), tensorHom_comp_tensorHom,
      (OR r).orth j k (Ne.symm hk), MonoidalPreadditive.zero_tensor, Limits.zero_comp,
      Limits.comp_zero, Limits.comp_zero]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- The projections onto the components and the inclusions of the components, at a product of two
remainders of the sum, sum to the identity when products of two distinct components vanish. -/
theorem sum_proj_incl (hzero : ∀ j k, j ≠ k → ∀ i l, 𝟙 (Rj j i ⊗ Rj k l) = 0) (i : Option κ) (l : κ) :
    ∑ j, (sumRemπ OR j i ⊗ₘ dK.adjoint ((OR l).ι j)) ≫ (sumRemι OR j i ⊗ₘ (OR l).ι j) =
      𝟙 (rem R i ⊗ R l) := by
  rcases i with _ | i
  · change ∑ j, (𝟙 _ ⊗ₘ dK.adjoint ((OR l).ι j)) ≫ (𝟙 _ ⊗ₘ (OR l).ι j) = 𝟙 _
    simp only [tensorHom_comp_tensorHom, Category.id_comp]
    rw [← tensor_sum, (OR l).total, id_tensorHom_id]
  · change ∑ j, (dK.adjoint ((OR i).ι j) ⊗ₘ dK.adjoint ((OR l).ι j)) ≫ ((OR i).ι j ⊗ₘ (OR l).ι j) = 𝟙 _
    have hcross : ∀ j k, j ≠ k → (dK.adjoint ((OR i).ι j) ⊗ₘ dK.adjoint ((OR l).ι k)) ≫
        ((OR i).ι j ⊗ₘ (OR l).ι k) = 0 := by
      intro j k hjk
      rw [eq_zero_of_id_eq_zero_left (hzero j k hjk i l) ((OR i).ι j ⊗ₘ (OR l).ι k), Limits.comp_zero]
    have hsum : (∑ j, (dK.adjoint ((OR i).ι j) ⊗ₘ dK.adjoint ((OR l).ι j)) ≫ ((OR i).ι j ⊗ₘ (OR l).ι j)) =
        ∑ j, ∑ k, (dK.adjoint ((OR i).ι j) ⊗ₘ dK.adjoint ((OR l).ι k)) ≫ ((OR i).ι j ⊗ₘ (OR l).ι k) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single j]
      · intro k _ hk; exact hcross j k (Ne.symm hk)
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hid : 𝟙 (R i ⊗ R l) = (∑ j, dK.adjoint ((OR i).ι j) ≫ (OR i).ι j) ⊗ₘ
        (∑ k, dK.adjoint ((OR l).ι k) ≫ (OR l).ι k) := by
      rw [(OR i).total, (OR l).total, id_tensorHom_id]
    rw [hsum, hid, sum_tensor]
    simp only [tensor_sum, tensorHom_comp_tensorHom]

/-- **The summed comparisons are an isometric column of `m` maps** of the sum, when every component
has an isometric column of `m` maps with common targets `(r_t, V_t)`. -/
theorem summedBlocks_isometric (hzero : ∀ j k, j ≠ k → ∀ i l, 𝟙 (Rj j i ⊗ Rj k l) = 0)
    (i : Option κ) (l : κ) {m : ℕ} (tag : Fin m → κ × Word Λ)
    (F : ∀ t j, rem (Rj j) i ⊗ Rj j l ⟶ Rj j (tag t).1 ⊗ real (Dj j) (tag t).2)
    (hF : ∀ j, ∑ t, F t j ≫ dK.adjoint (F t j) = 𝟙 _) :
    ∑ t, summedBlock OR OD i l (tag t).1 (tag t).2 (F t) ≫
      dK.adjoint (summedBlock OR OD i l (tag t).1 (tag t).2 (F t)) = 𝟙 (rem R i ⊗ R l) := by
  simp only [summedBlock_iso]
  rw [Finset.sum_comm]
  have e : ∀ j, ∑ t, (sumRemπ OR j i ⊗ₘ dK.adjoint ((OR l).ι j)) ≫ (F t j ≫ dK.adjoint (F t j)) ≫
      (sumRemι OR j i ⊗ₘ (OR l).ι j) =
      (sumRemπ OR j i ⊗ₘ dK.adjoint ((OR l).ι j)) ≫ (sumRemι OR j i ⊗ₘ (OR l).ι j) := by
    intro j
    rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, hF j, Category.id_comp]
  simp only [e]
  exact sum_proj_incl OR hzero i l

end Summed

end SymPlGH.Decision.Spaces.Pair
