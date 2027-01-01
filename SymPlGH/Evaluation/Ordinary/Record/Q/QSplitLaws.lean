module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QReadCalc
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Module laws of splits and cups in a monoidal category

Section 17 (the actions of the strand on `X`), Lemma 17.27 (the cup of `X^∨ X` by the left action on the dual).

Pure monoidal consequences of the Frobenius laws: a split which is its adjoint action after the cup of the strand is
a map of right modules (`split_frob_right`) and of left modules for a commuting left action (`split_left_comm`); a cup
through an associative left action, or slid through a right action, is a map of modules (`cup_left_comm`,
`cup_right_comm`), and so is its adjoint (`cup_adjLeft`, `cup_adjRight`); the mate of a slide across a duality is the
balance of its evaluation (`mate_middle`), which balances the adjoint cup (`cupAdj_mid`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open CategoryTheory MonoidalCategory

universe u v

section Coherence

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **The adjoint action followed by the split is the adjoint action twisted through the coproduct**, for a split
that is the adjoint action after the cup and an associative adjoint action. -/
theorem split_frob_right {x a : C} (s : x ⟶ x ⊗ a) (r : x ⊗ a ⟶ x) (μ : a ⊗ a ⟶ a) (c : 𝟙_ C ⟶ a ⊗ a)
    (δ : a ⟶ a ⊗ a) (hs : s = (ρ_ x).inv ≫ (x ◁ c) ≫ (α_ _ _ _).inv ≫ (r ▷ a))
    (hr : (r ▷ a) ≫ r = (α_ _ _ _).hom ≫ (x ◁ μ) ≫ r)
    (hδ : (ρ_ a).inv ≫ (a ◁ c) ≫ (α_ _ _ _).inv ≫ (μ ▷ a) = δ) :
    r ≫ s = (x ◁ δ) ≫ (α_ _ _ _).inv ≫ (r ▷ a) := by
  rw [hs, ← hδ]
  calc r ≫ (ρ_ x).inv ≫ (x ◁ c) ≫ (α_ _ _ _).inv ≫ (r ▷ a)
      = (ρ_ _).inv ≫ ((x ⊗ a) ◁ c) ≫ (α_ _ _ _).inv ≫ (((r ▷ a) ≫ r) ▷ a) := by
        rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, associator_inv_naturality_left_assoc,
          comp_whiskerRight]
    _ = (ρ_ _).inv ≫ ((x ⊗ a) ◁ c) ≫ (α_ _ _ _).inv ≫ (((α_ _ _ _).hom ≫ (x ◁ μ) ≫ r) ▷ a) := by rw [hr]
    _ = _ := by monoidal

/-- **The split carries a left action of its input to the left action on its first output**, for a split that is the
adjoint action after the cup and a left action commuting with the adjoint action. -/
theorem split_left_comm {n x a : C} (s : x ⟶ x ⊗ a) (r : x ⊗ a ⟶ x) (l : n ⊗ x ⟶ x) (c : 𝟙_ C ⟶ a ⊗ a)
    (hs : s = (ρ_ x).inv ≫ (x ◁ c) ≫ (α_ _ _ _).inv ≫ (r ▷ a))
    (hl : (l ▷ a) ≫ r = (α_ _ _ _).hom ≫ (n ◁ r) ≫ l) :
    (n ◁ s) ≫ (α_ _ _ _).inv ≫ (l ▷ a) = l ≫ s := by
  rw [hs]
  calc (n ◁ ((ρ_ x).inv ≫ (x ◁ c) ≫ (α_ _ _ _).inv ≫ (r ▷ a))) ≫ (α_ _ _ _).inv ≫ (l ▷ a)
      = (n ◁ (ρ_ x).inv) ≫ (n ◁ x ◁ c) ≫ (n ◁ (α_ _ _ _).inv) ≫ (α_ _ _ _).inv ≫ ((n ◁ r) ▷ a) ≫ (l ▷ a) := by
        rw [← associator_inv_naturality_middle_assoc]; simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = (ρ_ _).inv ≫ ((n ⊗ x) ◁ c) ≫ (α_ _ _ _).inv ≫ (((α_ _ _ _).hom ≫ (n ◁ r) ≫ l) ▷ a) := by
        simp only [comp_whiskerRight]; monoidal
    _ = (ρ_ _).inv ≫ ((n ⊗ x) ◁ c) ≫ (α_ _ _ _).inv ≫ (((l ▷ a) ≫ r) ▷ a) := by rw [hl]
    _ = l ≫ (ρ_ x).inv ≫ (x ◁ c) ≫ (α_ _ _ _).inv ≫ (r ▷ a) := by
        rw [comp_whiskerRight, ← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
          ← rightUnitor_inv_naturality_assoc]

/-- **A cup through an associative left action is a map of left modules.** -/
theorem cup_left_comm {A X Y : C} (l : A ⊗ X ⟶ X) (μ : A ⊗ A ⟶ A) (Ω : 𝟙_ C ⟶ X ⊗ Y)
    (hl : (A ◁ l) ≫ l = (α_ _ _ _).inv ≫ (μ ▷ X) ≫ l) :
    (A ◁ ((ρ_ A).inv ≫ (A ◁ Ω) ≫ (α_ _ _ _).inv ≫ (l ▷ Y))) ≫ (α_ _ _ _).inv ≫ (l ▷ Y) =
      μ ≫ (ρ_ A).inv ≫ (A ◁ Ω) ≫ (α_ _ _ _).inv ≫ (l ▷ Y) := by
  calc _ = (A ◁ (ρ_ A).inv) ≫ (A ◁ A ◁ Ω) ≫ (A ◁ (α_ _ _ _).inv) ≫ (α_ _ _ _).inv ≫ (((A ◁ l) ≫ l) ▷ Y) := by
        rw [comp_whiskerRight, ← associator_inv_naturality_middle_assoc]
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = (A ◁ (ρ_ A).inv) ≫ (A ◁ A ◁ Ω) ≫ (A ◁ (α_ _ _ _).inv) ≫ (α_ _ _ _).inv ≫
        (((α_ _ _ _).inv ≫ (μ ▷ X) ≫ l) ▷ Y) := by rw [hl]
    _ = (ρ_ _).inv ≫ ((A ⊗ A) ◁ Ω) ≫ (α_ _ _ _).inv ≫ ((μ ▷ X) ▷ Y) ≫ (l ▷ Y) := by
        simp only [comp_whiskerRight]; monoidal
    _ = _ := by
        rw [← associator_inv_naturality_left_assoc, whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc]

/-- **A slid cup through an associative right action is a map of right modules.** -/
theorem cup_right_comm {A X Y : C} (r : Y ⊗ A ⟶ Y) (μ : A ⊗ A ⟶ A) (Ω : 𝟙_ C ⟶ X ⊗ Y)
    (hr : (r ▷ A) ≫ r = (α_ _ _ _).hom ≫ (Y ◁ μ) ≫ r) :
    (((λ_ A).inv ≫ (Ω ▷ A) ≫ (α_ _ _ _).hom ≫ (X ◁ r)) ▷ A) ≫ (α_ _ _ _).hom ≫ (X ◁ r) =
      μ ≫ (λ_ A).inv ≫ (Ω ▷ A) ≫ (α_ _ _ _).hom ≫ (X ◁ r) := by
  calc _ = ((λ_ A).inv ▷ A) ≫ ((Ω ▷ A) ▷ A) ≫ ((α_ _ _ _).hom ▷ A) ≫ (α_ _ _ _).hom ≫ (X ◁ ((r ▷ A) ≫ r)) := by
        rw [MonoidalCategory.whiskerLeft_comp, ← associator_naturality_middle_assoc]
        simp only [comp_whiskerRight, Category.assoc]
    _ = ((λ_ A).inv ▷ A) ≫ ((Ω ▷ A) ▷ A) ≫ ((α_ _ _ _).hom ▷ A) ≫ (α_ _ _ _).hom ≫
        (X ◁ ((α_ _ _ _).hom ≫ (Y ◁ μ) ≫ r)) := by rw [hr]
    _ = (λ_ _).inv ≫ (Ω ▷ (A ⊗ A)) ≫ (α_ _ _ _).hom ≫ (X ◁ Y ◁ μ) ≫ (X ◁ r) := by
        simp only [MonoidalCategory.whiskerLeft_comp]; monoidal
    _ = _ := by
        rw [← associator_naturality_right_assoc, ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]

/-- **A duality carries a slide of the actions across its cup to the balance of its cap** (the mate of the slide): if
the right action on `X` on the second leg of the cup `c : 𝟙 → Y ⊗ X` is the left action on `Y` on its first leg, the
evaluation `e : X ⊗ Y → 𝟙` is balanced between the right action on `X` and the left action on `Y`. -/
theorem mate_middle {X Y A : C} (c : 𝟙_ C ⟶ Y ⊗ X) (e : X ⊗ Y ⟶ 𝟙_ C)
    (zX : (X ◁ c) ≫ (α_ _ _ _).inv ≫ (e ▷ X) = (ρ_ X).hom ≫ (λ_ X).inv)
    (zY : (c ▷ Y) ≫ (α_ _ _ _).hom ≫ (Y ◁ e) = (λ_ Y).hom ≫ (ρ_ Y).inv) (r : X ⊗ A ⟶ X) (l : A ⊗ Y ⟶ Y)
    (hs : (λ_ A).inv ≫ (c ▷ A) ≫ (α_ _ _ _).hom ≫ (Y ◁ r) = (ρ_ A).inv ≫ (A ◁ c) ≫ (α_ _ _ _).inv ≫ (l ▷ X)) :
    (α_ X A Y).inv ≫ (r ▷ Y) ≫ e = (X ◁ l) ≫ e := by
  let _ : ExactPairing Y X := ⟨c, e, zX, zY⟩
  have h1 : (ρ_ _).inv ≫ ((X ⊗ A) ◁ c) ≫ (α_ _ _ _).inv ≫ (((r ▷ Y) ≫ e) ▷ X) = r ≫ (λ_ X).inv := by
    rw [comp_whiskerRight, ← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
      ← rightUnitor_inv_naturality_assoc, zX, Iso.inv_hom_id_assoc]
  have h2 : (ρ_ _).inv ≫ ((X ⊗ A) ◁ c) ≫ (α_ _ _ _).inv ≫ (((α_ X A Y).hom ≫ (X ◁ l) ≫ e) ▷ X) =
      r ≫ (λ_ X).inv := by
    calc _ = (X ◁ ((ρ_ A).inv ≫ (A ◁ c) ≫ (α_ _ _ _).inv ≫ (l ▷ X))) ≫ (α_ _ _ _).inv ≫ (e ▷ X) := by
          simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]; monoidal
      _ = (X ◁ ((λ_ A).inv ≫ (c ▷ A) ≫ (α_ _ _ _).hom)) ≫ (α_ _ _ _).inv ≫ ((X ⊗ Y) ◁ r) ≫ (e ▷ X) := by
          rw [← hs]; simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc,
            associator_inv_naturality_right_assoc]
      _ = (X ◁ ((λ_ A).inv ≫ (c ▷ A) ≫ (α_ _ _ _).hom)) ≫ (α_ _ _ _).inv ≫ (e ▷ (X ⊗ A)) ≫ (𝟙_ C ◁ r) := by
          rw [whisker_exchange]
      _ = (((ρ_ X).inv ≫ (X ◁ c) ≫ (α_ _ _ _).inv ≫ (e ▷ X)) ▷ A) ≫ (α_ _ _ _).hom ≫ (𝟙_ C ◁ r) := by
          simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]; monoidal
      _ = r ≫ (λ_ X).inv := by
          rw [zX, Iso.inv_hom_id_assoc, leftUnitor_inv_whiskerRight, Category.assoc, Iso.inv_hom_id_assoc,
            leftUnitor_inv_naturality]
  have hf := (tensorRightHomEquiv (X ⊗ A) Y X (𝟙_ C)).injective (h1.trans h2.symm)
  rw [hf, Iso.inv_hom_id_assoc]

/-- **The adjoint left action commutes with a right action** commuting with the left action, for the adjoint left
action given by the cup of the strand (the Frobenius law of the left action). -/
theorem adjLeft_right_comm {A X : C} (l : A ⊗ X ⟶ X) (r : X ⊗ A ⟶ X) (cA : 𝟙_ C ⟶ A ⊗ A) (la : X ⟶ A ⊗ X)
    (hla : la = (λ_ X).inv ≫ (cA ▷ X) ≫ (α_ _ _ _).hom ≫ (A ◁ l))
    (hlr : (l ▷ A) ≫ r = (α_ _ _ _).hom ≫ (A ◁ r) ≫ l) :
    r ≫ la = (la ▷ A) ≫ (α_ _ _ _).hom ≫ (A ◁ r) := by
  have hlr' : (A ◁ r) ≫ l = (α_ _ _ _).inv ≫ (l ▷ A) ≫ r := by rw [hlr, Iso.inv_hom_id_assoc]
  rw [hla]
  calc r ≫ (λ_ X).inv ≫ (cA ▷ X) ≫ (α_ _ _ _).hom ≫ (A ◁ l)
      = (λ_ _).inv ≫ (cA ▷ (X ⊗ A)) ≫ (α_ _ _ _).hom ≫ (A ◁ ((A ◁ r) ≫ l)) := by
        rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, associator_naturality_right_assoc,
          MonoidalCategory.whiskerLeft_comp]
    _ = (λ_ _).inv ≫ (cA ▷ (X ⊗ A)) ≫ (α_ _ _ _).hom ≫ (A ◁ ((α_ _ _ _).inv ≫ (l ▷ A) ≫ r)) := by rw [hlr']
    _ = _ := by simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]; monoidal

/-- **The adjoint of a cup through a left action is balanced**, when the evaluation is balanced and the adjoint left
action commutes with the right action. -/
theorem cupAdj_mid {A X Y : C} (r : X ⊗ A ⟶ X) (l' : A ⊗ Y ⟶ Y) (la : X ⟶ A ⊗ X) (e : X ⊗ Y ⟶ 𝟙_ C)
    (hcomm : r ≫ la = (la ▷ A) ≫ (α_ _ _ _).hom ≫ (A ◁ r))
    (hmate : (α_ X A Y).inv ≫ (r ▷ Y) ≫ e = (X ◁ l') ≫ e) :
    (α_ _ _ _).inv ≫ (r ▷ Y) ≫ (la ▷ Y) ≫ (α_ _ _ _).hom ≫ (A ◁ e) ≫ (ρ_ A).hom =
      (X ◁ l') ≫ (la ▷ Y) ≫ (α_ _ _ _).hom ≫ (A ◁ e) ≫ (ρ_ A).hom := by
  calc _ = (la ▷ (A ⊗ Y)) ≫ (α_ _ _ _).hom ≫ (A ◁ ((α_ X A Y).inv ≫ (r ▷ Y) ≫ e)) ≫ (ρ_ A).hom := by
        rw [← comp_whiskerRight_assoc, hcomm]
        simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]; monoidal
    _ = (la ▷ (A ⊗ Y)) ≫ (α_ _ _ _).hom ≫ (A ◁ ((X ◁ l') ≫ e)) ≫ (ρ_ A).hom := by rw [hmate]
    _ = _ := by
        rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← associator_naturality_right_assoc,
          ← whisker_exchange_assoc]

/-- **A cup carrying the product to a left action carries the coproduct to the adjoint left action**, for the adjoint
left action given by the cup of the strand and the coproduct given by the cup on its left. -/
theorem cup_adjLeft {A X Y : C} (cup : A ⟶ X ⊗ Y) (l : A ⊗ X ⟶ X) (μ : A ⊗ A ⟶ A) (cA : 𝟙_ C ⟶ A ⊗ A)
    (la : X ⟶ A ⊗ X) (δ : A ⟶ A ⊗ A) (hla : la = (λ_ X).inv ≫ (cA ▷ X) ≫ (α_ _ _ _).hom ≫ (A ◁ l))
    (hδ : (λ_ A).inv ≫ (cA ▷ A) ≫ (α_ _ _ _).hom ≫ (A ◁ μ) = δ)
    (hh : (A ◁ cup) ≫ (α_ _ _ _).inv ≫ (l ▷ Y) = μ ≫ cup) :
    cup ≫ (la ▷ Y) ≫ (α_ _ _ _).hom = δ ≫ (A ◁ cup) := by
  rw [← hδ, hla]
  have e : cup ≫ ((λ_ X).inv ▷ Y) ≫ ((cA ▷ X) ▷ Y) =
      (λ_ A).inv ≫ (cA ▷ A) ≫ ((A ⊗ A) ◁ cup) ≫ (α_ _ _ _).inv := by
    rw [leftUnitor_inv_whiskerRight, Category.assoc, ← associator_inv_naturality_left,
      reassoc_of% (leftUnitor_inv_naturality cup), whisker_exchange_assoc]
  calc cup ≫ (((λ_ X).inv ≫ (cA ▷ X) ≫ (α_ _ _ _).hom ≫ (A ◁ l)) ▷ Y) ≫ (α_ _ _ _).hom
      = (cup ≫ ((λ_ X).inv ▷ Y) ≫ ((cA ▷ X) ▷ Y)) ≫ ((α_ _ _ _).hom ▷ Y) ≫ ((A ◁ l) ▷ Y) ≫ (α_ _ _ _).hom := by
        simp only [comp_whiskerRight, Category.assoc]
    _ = (λ_ A).inv ≫ (cA ▷ A) ≫ (α_ _ _ _).hom ≫ (A ◁ ((A ◁ cup) ≫ (α_ _ _ _).inv ≫ (l ▷ Y))) := by
        rw [e]; simp only [MonoidalCategory.whiskerLeft_comp]; monoidal
    _ = _ := by rw [hh, MonoidalCategory.whiskerLeft_comp]; simp only [Category.assoc]

/-- **A cup carrying the product to a right action carries the coproduct to the adjoint right action**, for the adjoint
right action given by the cup of the strand and the coproduct given by the cup on its right. -/
theorem cup_adjRight {A X Y : C} (cup : A ⟶ X ⊗ Y) (r : Y ⊗ A ⟶ Y) (μ : A ⊗ A ⟶ A) (cA : 𝟙_ C ⟶ A ⊗ A)
    (s : Y ⟶ Y ⊗ A) (δ : A ⟶ A ⊗ A) (hs : s = (ρ_ Y).inv ≫ (Y ◁ cA) ≫ (α_ _ _ _).inv ≫ (r ▷ A))
    (hδ : (ρ_ A).inv ≫ (A ◁ cA) ≫ (α_ _ _ _).inv ≫ (μ ▷ A) = δ)
    (ht : (cup ▷ A) ≫ (α_ _ _ _).hom ≫ (X ◁ r) = μ ≫ cup) :
    cup ≫ (X ◁ s) ≫ (α_ _ _ _).inv = δ ≫ (cup ▷ A) := by
  rw [← hδ, hs]
  have e : cup ≫ (X ◁ (ρ_ Y).inv) ≫ (X ◁ Y ◁ cA) =
      (ρ_ A).inv ≫ (A ◁ cA) ≫ (cup ▷ (A ⊗ A)) ≫ (α_ _ _ _).hom := by
    rw [MonoidalCategory.whiskerLeft_rightUnitor_inv, Category.assoc, ← associator_naturality_right,
      reassoc_of% (rightUnitor_inv_naturality cup), ← whisker_exchange_assoc]
  calc cup ≫ (X ◁ ((ρ_ Y).inv ≫ (Y ◁ cA) ≫ (α_ _ _ _).inv ≫ (r ▷ A))) ≫ (α_ _ _ _).inv
      = (cup ≫ (X ◁ (ρ_ Y).inv) ≫ (X ◁ Y ◁ cA)) ≫ (X ◁ (α_ _ _ _).inv) ≫ (X ◁ (r ▷ A)) ≫ (α_ _ _ _).inv := by
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = (ρ_ A).inv ≫ (A ◁ cA) ≫ (α_ _ _ _).inv ≫ (((cup ▷ A) ≫ (α_ _ _ _).hom ≫ (X ◁ r)) ▷ A) := by
        rw [e]; simp only [comp_whiskerRight]; monoidal
    _ = _ := by rw [ht, comp_whiskerRight]; simp only [Category.assoc]

end Coherence

end SymPlGH.Evaluation.Ordinary.TypedRecord
