module

public import SymPlGH.Evaluation.Odd.Structure.CrossedLoopsRanges

/-!
# The grade laws of a product from a fusion relation on the grade labels (Lemma 15.17)

See Lemma 15.17.

Grade maps `Q k` summing to the identity on the image of a product `m`, and a relation `N g h k` on the labels (the
grades `k` reached by products of grades `g` and `h`), with the product of grades `g`, `h` having no part of a grade
`k` outside `N g h`. When the zero grade `g₀` is reached only by opposite grades and opposite grades reach only `g₀`,
the product of grades not opposite has no grade-zero part and the product of opposite grades is of grade zero: the
premises `hgrMul0` and `hgrMul` of `RangeFrobenius.BlockGrades`. For a group of grades `N g h k` is `k = g + h`.

* `RangeFrobenius.GradeFusion`: these premises;
* `RangeFrobenius.GradeFusion.mul_zero`, `mul_opp`: **the two grade laws of the product**;
* `RangeFrobenius.GradeFusion.of_add`: the fusion relation of an addition of the labels.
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

/-- **A fusion relation of grade maps for a product** (Lemma 15.17): grade maps summing to the identity on the image
of the product, the product of grades `g`, `h` without part of a grade `k` outside `N g h`, the zero grade reached only
by opposite grades, and opposite grades reaching only the zero grade. -/
structure GradeFusion {H : C} (m : H ⊗ H ⟶ H) {G : Type} [Fintype G] (Q : G → (H ⟶ H)) (τ : G → G) (g₀ : G)
    (N : G → G → G → Prop) : Prop where
  hsum : m ≫ ∑ k, Q k = m
  hfus : ∀ g h k, ¬ N g h k → (Q g ⊗ₘ Q h) ≫ m ≫ Q k = 0
  hzero : ∀ g h, N g h g₀ → h = τ g
  hopp : ∀ g k, N g (τ g) k → k = g₀

namespace GradeFusion

variable {H : C} {m : H ⊗ H ⟶ H} {G : Type} [Fintype G] {Q : G → (H ⟶ H)} {τ : G → G} {g₀ : G}
  {N : G → G → G → Prop} (F : GradeFusion m Q τ g₀ N)
include F

/-- **The product of grades not opposite has no grade-zero part.** -/
theorem mul_zero (g h : G) (hgh : h ≠ τ g) : (Q g ⊗ₘ Q h) ≫ m ≫ Q g₀ = 0 :=
  F.hfus g h g₀ fun hN => hgh (F.hzero g h hN)

/-- **The product of opposite grades is of grade zero.** -/
theorem mul_opp (g : G) : (Q g ⊗ₘ Q (τ g)) ≫ m ≫ Q g₀ = (Q g ⊗ₘ Q (τ g)) ≫ m := by
  have e : (Q g ⊗ₘ Q (τ g)) ≫ m = ∑ k, (Q g ⊗ₘ Q (τ g)) ≫ m ≫ Q k := by
    conv_lhs => rw [← F.hsum]
    rw [Preadditive.comp_sum]
    simp only [Preadditive.comp_sum]
  rw [e, Finset.sum_eq_single g₀ (fun k _ hk => F.hfus g (τ g) k fun hN => hk (F.hopp g k hN))
    (fun h => absurd (Finset.mem_univ _) h)]

end GradeFusion

end RangeFrobenius

end SymPlGH.Evaluation.Odd.Structure
