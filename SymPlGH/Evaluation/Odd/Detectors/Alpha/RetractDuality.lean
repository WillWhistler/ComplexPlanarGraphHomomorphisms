module

public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.Meta.UnusedNames
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Tactic.Alias
public import Batteries.Tactic.SeqFocus
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.GRewrite

/-!
# Dualities restricted to retracts with mate projections (Section 44)

See Section 44. A duality `η : 𝟙 → P ⊗ Q`, `ε : Q ⊗ P → 𝟙` restricts to retracts `A` of `P` and `B` of
`Q` (`i : A → P`, `r : P → A`, `j : B → Q`, `s : Q → B` with `i r = 1`, `j s = 1`) when the two
projections `r i` and `s j` are mates under the cup: `η (r i ⊗ 1) = η (1 ⊗ s j)`. The restricted cup is
`η (r ⊗ s)` and the restricted cap `(j ⊗ i) ε` (`retract_zig`, `retract_zag`).
-/

@[expose] public section

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory

variable {E : Type*} [Category E] [MonoidalCategory E]
variable {A B P Q : E} (η : 𝟙_ E ⟶ P ⊗ Q) (ε : Q ⊗ P ⟶ 𝟙_ E) (i : A ⟶ P) (r : P ⟶ A) (j : B ⟶ Q)
  (s : Q ⟶ B)

/-- **The snake on `B`** of the restricted duality. -/
theorem retract_zig (zig : Q ◁ η ≫ (α_ Q P Q).inv ≫ ε ▷ Q = (ρ_ Q).hom ≫ (λ_ Q).inv)
    (hjs : j ≫ s = 𝟙 B) (mate : η ≫ (r ≫ i) ▷ Q = η ≫ P ◁ (s ≫ j)) :
    B ◁ (η ≫ (r ⊗ₘ s)) ≫ (α_ B A B).inv ≫ ((j ⊗ₘ i) ≫ ε) ▷ B = (ρ_ B).hom ≫ (λ_ B).inv := by
  calc B ◁ (η ≫ (r ⊗ₘ s)) ≫ (α_ B A B).inv ≫ ((j ⊗ₘ i) ≫ ε) ▷ B
      = (B ◁ (η ≫ (r ⊗ₘ s)) ≫ j ▷ (A ⊗ B)) ≫ (α_ Q A B).inv ≫ (Q ◁ i) ▷ B ≫ ε ▷ B := by
        rw [MonoidalCategory.tensorHom_def j i]; monoidal
    _ = (j ▷ 𝟙_ E ≫ Q ◁ (η ≫ (r ⊗ₘ s))) ≫ (α_ Q A B).inv ≫ (Q ◁ i) ▷ B ≫ ε ▷ B := by
        rw [whisker_exchange]
    _ = j ▷ 𝟙_ E ≫ Q ◁ η ≫ Q ◁ (r ▷ Q) ≫ (α_ Q A Q).inv ≫
          ((Q ⊗ A) ◁ s ≫ (Q ◁ i) ▷ B) ≫ ε ▷ B := by
        rw [MonoidalCategory.tensorHom_def r s]; monoidal
    _ = j ▷ 𝟙_ E ≫ Q ◁ η ≫ Q ◁ (r ▷ Q) ≫ (α_ Q A Q).inv ≫
          (Q ◁ i) ▷ Q ≫ ((Q ⊗ P) ◁ s ≫ ε ▷ B) := by
        rw [whisker_exchange]; simp only [Category.assoc]
    _ = j ▷ 𝟙_ E ≫ Q ◁ η ≫ Q ◁ (r ▷ Q) ≫ (α_ Q A Q).inv ≫
          (Q ◁ i) ▷ Q ≫ (ε ▷ Q ≫ 𝟙_ E ◁ s) := by
        rw [whisker_exchange]
    _ = j ▷ 𝟙_ E ≫ Q ◁ (η ≫ (r ≫ i) ▷ Q) ≫ (α_ Q P Q).inv ≫ ε ▷ Q ≫ 𝟙_ E ◁ s := by
        monoidal
    _ = j ▷ 𝟙_ E ≫ Q ◁ η ≫ (α_ Q P Q).inv ≫ ((Q ⊗ P) ◁ (s ≫ j) ≫ ε ▷ Q) ≫ 𝟙_ E ◁ s := by
        rw [mate]; monoidal
    _ = j ▷ 𝟙_ E ≫ (Q ◁ η ≫ (α_ Q P Q).inv ≫ ε ▷ Q) ≫ 𝟙_ E ◁ (s ≫ j) ≫ 𝟙_ E ◁ s := by
        rw [whisker_exchange]; simp only [Category.assoc]
    _ = (ρ_ B).hom ≫ (λ_ B).inv ≫ 𝟙_ E ◁ (j ≫ s ≫ j ≫ s) := by
        rw [zig]; monoidal
    _ = _ := by rw [reassoc_of% hjs, hjs, MonoidalCategory.whiskerLeft_id, Category.comp_id]

/-- **The snake on `A`** of the restricted duality. -/
theorem retract_zag (zag : η ▷ P ≫ (α_ P Q P).hom ≫ P ◁ ε = (λ_ P).hom ≫ (ρ_ P).inv)
    (hir : i ≫ r = 𝟙 A) (mate : η ≫ (r ≫ i) ▷ Q = η ≫ P ◁ (s ≫ j)) :
    (η ≫ (r ⊗ₘ s)) ▷ A ≫ (α_ A B A).hom ≫ A ◁ ((j ⊗ₘ i) ≫ ε) = (λ_ A).hom ≫ (ρ_ A).inv := by
  calc (η ≫ (r ⊗ₘ s)) ▷ A ≫ (α_ A B A).hom ≫ A ◁ ((j ⊗ₘ i) ≫ ε)
      = ((η ≫ (r ⊗ₘ s)) ▷ A ≫ (A ⊗ B) ◁ i) ≫ (α_ A B P).hom ≫ A ◁ (j ▷ P) ≫ A ◁ ε := by
        rw [MonoidalCategory.tensorHom_def' j i]; monoidal
    _ = (𝟙_ E ◁ i ≫ (η ≫ (r ⊗ₘ s)) ▷ P) ≫ (α_ A B P).hom ≫ A ◁ (j ▷ P) ≫ A ◁ ε := by
        rw [← whisker_exchange]
    _ = 𝟙_ E ◁ i ≫ η ▷ P ≫ (α_ P Q P).hom ≫ P ◁ (s ▷ P) ≫ (r ▷ (B ⊗ P) ≫ A ◁ (j ▷ P)) ≫
          A ◁ ε := by
        rw [MonoidalCategory.tensorHom_def' r s]; monoidal
    _ = 𝟙_ E ◁ i ≫ η ▷ P ≫ (α_ P Q P).hom ≫ P ◁ (s ▷ P) ≫ P ◁ (j ▷ P) ≫ (r ▷ (Q ⊗ P) ≫ A ◁ ε) := by
        rw [← whisker_exchange]; simp only [Category.assoc]
    _ = 𝟙_ E ◁ i ≫ η ▷ P ≫ (α_ P Q P).hom ≫ P ◁ ((s ≫ j) ▷ P) ≫ (P ◁ ε ≫ r ▷ 𝟙_ E) := by
        rw [← whisker_exchange]; simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = 𝟙_ E ◁ i ≫ (η ≫ P ◁ (s ≫ j)) ▷ P ≫ (α_ P Q P).hom ≫ P ◁ ε ≫ r ▷ 𝟙_ E := by
        monoidal
    _ = 𝟙_ E ◁ i ≫ (η ≫ (r ≫ i) ▷ Q) ▷ P ≫ (α_ P Q P).hom ≫ P ◁ ε ≫ r ▷ 𝟙_ E := by
        rw [mate]
    _ = 𝟙_ E ◁ i ≫ (η ▷ P ≫ ((r ≫ i) ▷ Q) ▷ P ≫ (α_ P Q P).hom ≫ P ◁ ε) ≫ r ▷ 𝟙_ E := by
        simp only [comp_whiskerRight, Category.assoc]
    _ = 𝟙_ E ◁ i ≫ (η ▷ P ≫ (α_ P Q P).hom ≫ ((r ≫ i) ▷ (Q ⊗ P) ≫ P ◁ ε)) ≫ r ▷ 𝟙_ E := by
        monoidal
    _ = 𝟙_ E ◁ i ≫ ((η ▷ P ≫ (α_ P Q P).hom ≫ P ◁ ε) ≫ (r ≫ i) ▷ 𝟙_ E) ≫ r ▷ 𝟙_ E := by
        rw [← whisker_exchange]; simp only [Category.assoc]
    _ = (λ_ A).hom ≫ (ρ_ A).inv ≫ (i ≫ r ≫ i ≫ r) ▷ 𝟙_ E := by
        rw [zag]; monoidal
    _ = _ := by rw [reassoc_of% hir, hir, MonoidalCategory.id_whiskerRight, Category.comp_id]

end SymPlGH.Evaluation.Odd.Detectors.Alpha
