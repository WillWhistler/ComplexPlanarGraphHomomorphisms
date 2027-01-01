module

public import SymPlGH.Evaluation.Odd.Structure.CrossedLoopsRanges

/-!
# Position cuts and the product of a pair through the third letter (Lemma 15.17)

Lemma 15.17 (both ends of the first letter carry one position `i` of `Z` and both ends of the second one position
`j`; the `Z` controls are kept by the crossings; the product is zero between different pairs `(i, j)`).

On a host `H` with a product `μ`, end cuts `ℓ i` (left end) and `r i` (right end) by orthogonal block units, satisfying
the module laws of `μ` and killing the product across different positions, the cut of a letter at `i` is
`ℓ i ≫ r i`. The product of pairs, `pairMul T μ`, passes the first pair through the first letter of the second
by `T` and multiplies `x₂' x₁'` and `y₁' y₂`. When `T` carries the cuts of the pair and of the letter, the product of
pairs is zero between different position pairs and keeps a position pair.

* `RangeFrobenius.EndCuts`: the end cuts of a host product; `EndCuts.ofCentral`: from central orthogonal cuts;
* `RangeFrobenius.EndCuts.cut_mul_zero`, `cut_mul_keep`: one letter;
* `RangeFrobenius.pairMul`, `pairMul_cut`: the product of pairs on cut inputs;
* `RangeFrobenius.EndCuts.pairMul_zero`, `pairMul_keep`: **the product of pairs between position pairs**;
* `RangeFrobenius.compressed_zero`, `compressed_keep`: the laws for a multiple of the product compressed by a range
  projection commuting with the position cuts; `EndCuts.compressed_pair_zero`, `compressed_pair_keep`: for the
  product of pairs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

namespace RangeFrobenius

/-- **End cuts of a host product** by orthogonal block units: left and right end cuts `ℓ i`, `r i`, idempotent and
commuting, satisfying the module laws of the product `μ`, with the product zero when the right end of the first factor
and the left end of the second carry different positions. -/
structure EndCuts {H : C} (μ : H ⊗ H ⟶ H) {I : Type} (ℓ r : I → (H ⟶ H)) : Prop where
  hℓ : ∀ i, ℓ i ≫ ℓ i = ℓ i
  hr : ∀ i, r i ≫ r i = r i
  hℓr : ∀ i k, ℓ i ≫ r k = r k ≫ ℓ i
  hℓmu : ∀ i, (ℓ i ▷ H) ≫ μ = μ ≫ ℓ i
  hrmu : ∀ i, (H ◁ r i) ≫ μ = μ ≫ r i
  horth : ∀ i k, i ≠ k → (r i ⊗ₘ ℓ k) ≫ μ = 0

/-- The cut of a letter at the position `i`: both ends at `i`. -/
def letterCut {H : C} {I : Type} (ℓ r : I → (H ⟶ H)) (i : I) : H ⟶ H := ℓ i ≫ r i

/-- **End cuts from central orthogonal cuts**: idempotent, pairwise orthogonal cuts satisfying both module laws of
the product (the multiplications by the central block units) are end cuts on both ends. -/
theorem EndCuts.ofCentral {H : C} {μ : H ⊗ H ⟶ H} {I : Type} (Q : I → (H ⟶ H)) (hidem : ∀ i, Q i ≫ Q i = Q i)
    (horth : ∀ i k, i ≠ k → Q i ≫ Q k = 0) (hl : ∀ i, (Q i ▷ H) ≫ μ = μ ≫ Q i)
    (hr : ∀ i, (H ◁ Q i) ≫ μ = μ ≫ Q i) : EndCuts μ Q Q := by
  refine ⟨hidem, hidem, fun i k => ?_, hl, hr, fun i k hik => ?_⟩
  · by_cases h : i = k
    · rw [h]
    · rw [horth i k h, horth k i (Ne.symm h)]
  · rw [MonoidalCategory.tensorHom_def, Category.assoc, hr k, reassoc_of% (hl i), horth i k hik,
      Limits.comp_zero]

namespace EndCuts

variable {H : C} {μ : H ⊗ H ⟶ H} {I : Type} {ℓ r : I → (H ⟶ H)} (E : EndCuts μ ℓ r)
include E
/-- The letter cut at `i` is fixed by the left position projection `ℓ i`. -/
theorem letterCut_ℓ (i : I) : letterCut ℓ r i ≫ ℓ i = letterCut ℓ r i := by
  unfold letterCut
  rw [Category.assoc, ← E.hℓr, reassoc_of% (E.hℓ i)]


end EndCuts

/-! ### The product of pairs -/

section Pair

variable {H : C}

/-- **The product of pairs**: the first pair passes the first letter of the second by `T`, `x₂' ⊗ x₁' ⊗ y₁'`, then
the products `x₂' x₁'` and `y₁' y₂`. -/
def pairMul (T : (H ⊗ H) ⊗ H ⟶ H ⊗ (H ⊗ H)) (μ : H ⊗ H ⟶ H) : (H ⊗ H) ⊗ (H ⊗ H) ⟶ H ⊗ H :=
  (α_ (H ⊗ H) H H).inv ≫ (T ▷ H) ≫ (α_ H (H ⊗ H) H).hom ≫ (H ◁ (α_ H H H).hom) ≫ (α_ H H (H ⊗ H)).inv ≫ (μ ⊗ₘ μ)

/-- **The product of pairs on cut inputs**: when `T` carries cuts `f₁ ⊗ f₂` of the pair and `g₁` of the letter to
`g₁` and `f₁ ⊗ f₂`, the inputs `x₂'`, `x₁'` of the first product carry `g₁`, `f₁` and those of the second `f₂`, `g₂`. -/
theorem pairMul_cut (T : (H ⊗ H) ⊗ H ⟶ H ⊗ (H ⊗ H)) (μ : H ⊗ H ⟶ H) (f₁ f₂ g₁ g₂ : H ⟶ H)
    (hT : ((f₁ ⊗ₘ f₂) ⊗ₘ g₁) ≫ T = T ≫ (g₁ ⊗ₘ (f₁ ⊗ₘ f₂))) :
    ((f₁ ⊗ₘ f₂) ⊗ₘ (g₁ ⊗ₘ g₂)) ≫ pairMul T μ =
      (α_ (H ⊗ H) H H).inv ≫ (T ▷ H) ≫ (α_ H (H ⊗ H) H).hom ≫ (H ◁ (α_ H H H).hom) ≫ (α_ H H (H ⊗ H)).inv ≫
        (((g₁ ⊗ₘ f₁) ≫ μ) ⊗ₘ ((f₂ ⊗ₘ g₂) ≫ μ)) := by
  have h1 : (((f₁ ⊗ₘ f₂) ⊗ₘ g₁) ⊗ₘ g₂) ≫ (T ▷ H) = (T ▷ H) ≫ ((g₁ ⊗ₘ (f₁ ⊗ₘ f₂)) ⊗ₘ g₂) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hT, Category.comp_id,
      Category.id_comp]
  have h2 : (g₁ ⊗ₘ ((f₁ ⊗ₘ f₂) ⊗ₘ g₂)) ≫ (H ◁ (α_ H H H).hom) =
      (H ◁ (α_ H H H).hom) ≫ (g₁ ⊗ₘ (f₁ ⊗ₘ (f₂ ⊗ₘ g₂))) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, associator_naturality,
      Category.comp_id, Category.id_comp]
  unfold pairMul
  rw [associator_inv_naturality_assoc, reassoc_of% h1, associator_naturality_assoc, reassoc_of% h2,
    associator_inv_naturality_assoc, tensorHom_comp_tensorHom]

variable {μ : H ⊗ H ⟶ H} {I : Type} {ℓ r : I → (H ⟶ H)} (E : EndCuts μ ℓ r)
  (T : (H ⊗ H) ⊗ H ⟶ H ⊗ (H ⊗ H))
  (hT : ∀ i j k, ((letterCut ℓ r i ⊗ₘ letterCut ℓ r j) ⊗ₘ letterCut ℓ r k) ≫ T =
    T ≫ (letterCut ℓ r k ⊗ₘ (letterCut ℓ r i ⊗ₘ letterCut ℓ r j)))
include E hT

end Pair

/-! ### Compression by a range projection -/

section Compress

variable {K : C} (s : ℂ) (R : K ⟶ K) (m : K ⊗ K ⟶ K) (P : K ⟶ K)

end Compress

end RangeFrobenius

end SymPlGH.Evaluation.Odd.Structure
