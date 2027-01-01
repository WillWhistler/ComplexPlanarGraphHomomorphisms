module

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
# Compressions of cabled crossings (Lemma 15.17)

Lemma 15.17 (the passages of the anchored range through the letters are the compressions of
the passages of the lift word).

For a retract `k ≫ kh = 𝟙` of an object `w` whose idempotent `e = kh ≫ k` is carried by the crossings of `w`, the
compression `(k ▷ T) ≫ P ≫ (T ◁ kh)` of the crossing through a tensor product, cabled factor after factor, is the
cable of the compressions (`compress_cable`); a carried idempotent is carried by the cable (`carried_cable`); and
compressions keep the squares of crossings with maps of the crossed objects (`compress_crossing_natural`), and so
do the passages of a tensor product (`tensorLeftMap_natural`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory

variable {C : Type*} [Category C] [MonoidalCategory C] {w R : C} {k : R ⟶ w} {kh : w ⟶ R} {e : w ⟶ w}

/-- **An idempotent carried by two crossings is carried by their cable.** -/
theorem carried_cable {T₁ T₂ : C} {P₁ : w ⊗ T₁ ⟶ T₁ ⊗ w} {P₂ : w ⊗ T₂ ⟶ T₂ ⊗ w}
    (h₁ : (e ▷ T₁) ≫ P₁ = P₁ ≫ (T₁ ◁ e)) (h₂ : (e ▷ T₂) ≫ P₂ = P₂ ≫ (T₂ ◁ e)) :
    (e ▷ (T₁ ⊗ T₂)) ≫ ((α_ w T₁ T₂).inv ≫ (P₁ ▷ T₂) ≫ (α_ T₁ w T₂).hom ≫ (T₁ ◁ P₂) ≫ (α_ T₁ T₂ w).inv) =
      ((α_ w T₁ T₂).inv ≫ (P₁ ▷ T₂) ≫ (α_ T₁ w T₂).hom ≫ (T₁ ◁ P₂) ≫ (α_ T₁ T₂ w).inv) ≫ ((T₁ ⊗ T₂) ◁ e) := by
  calc (e ▷ (T₁ ⊗ T₂)) ≫ ((α_ w T₁ T₂).inv ≫ (P₁ ▷ T₂) ≫ (α_ T₁ w T₂).hom ≫ (T₁ ◁ P₂) ≫ (α_ T₁ T₂ w).inv)
      = (α_ w T₁ T₂).inv ≫ (((e ▷ T₁) ≫ P₁) ▷ T₂) ≫ (α_ T₁ w T₂).hom ≫ (T₁ ◁ P₂) ≫ (α_ T₁ T₂ w).inv := by
        monoidal
    _ = (α_ w T₁ T₂).inv ≫ (P₁ ▷ T₂) ≫ (α_ T₁ w T₂).hom ≫ (T₁ ◁ ((e ▷ T₂) ≫ P₂)) ≫ (α_ T₁ T₂ w).inv := by
        rw [h₁]
        monoidal
    _ = _ := by
        rw [h₂]
        monoidal

/-- **The compression of a cable is the cable of the compressions**, for a retract whose idempotent the second
crossing carries. -/
theorem compress_cable (hk : k ≫ kh = 𝟙 R) (he : kh ≫ k = e) {T₁ T₂ : C} {P₁ : w ⊗ T₁ ⟶ T₁ ⊗ w}
    {P₂ : w ⊗ T₂ ⟶ T₂ ⊗ w} (h₂ : (e ▷ T₂) ≫ P₂ = P₂ ≫ (T₂ ◁ e)) :
    ((k ▷ (T₁ ⊗ T₂)) ≫ ((α_ w T₁ T₂).inv ≫ (P₁ ▷ T₂) ≫ (α_ T₁ w T₂).hom ≫ (T₁ ◁ P₂) ≫ (α_ T₁ T₂ w).inv) ≫
        ((T₁ ⊗ T₂) ◁ kh)) =
      (α_ R T₁ T₂).inv ≫ (((k ▷ T₁) ≫ P₁ ≫ (T₁ ◁ kh)) ▷ T₂) ≫ (α_ T₁ R T₂).hom ≫
        (T₁ ◁ ((k ▷ T₂) ≫ P₂ ≫ (T₂ ◁ kh))) ≫ (α_ T₁ T₂ R).inv := by
  have hek : e ≫ kh = kh := by rw [← he, Category.assoc, hk, Category.comp_id]
  symm
  calc (α_ R T₁ T₂).inv ≫ (((k ▷ T₁) ≫ P₁ ≫ (T₁ ◁ kh)) ▷ T₂) ≫ (α_ T₁ R T₂).hom ≫
        (T₁ ◁ ((k ▷ T₂) ≫ P₂ ≫ (T₂ ◁ kh))) ≫ (α_ T₁ T₂ R).inv
      = (k ▷ (T₁ ⊗ T₂)) ≫ (α_ w T₁ T₂).inv ≫ (P₁ ▷ T₂) ≫ (α_ T₁ w T₂).hom ≫
          (T₁ ◁ (((kh ≫ k) ▷ T₂) ≫ P₂ ≫ (T₂ ◁ kh))) ≫ (α_ T₁ T₂ R).inv := by
        monoidal
    _ = (k ▷ (T₁ ⊗ T₂)) ≫ (α_ w T₁ T₂).inv ≫ (P₁ ▷ T₂) ≫ (α_ T₁ w T₂).hom ≫
          (T₁ ◁ (P₂ ≫ (T₂ ◁ (e ≫ kh)))) ≫ (α_ T₁ T₂ R).inv := by
        rw [he, reassoc_of% h₂]
        simp only [MonoidalCategory.whiskerLeft_comp]
    _ = _ := by
        rw [hek]
        monoidal

/-- **A compression keeps the squares of crossings** with maps of the crossed objects. -/
theorem compress_crossing_natural {T T' : C} {P : w ⊗ T ⟶ T ⊗ w} {P' : w ⊗ T' ⟶ T' ⊗ w} {ψ : T ⟶ T'}
    (hP : (w ◁ ψ) ≫ P' = P ≫ (ψ ▷ w)) :
    (R ◁ ψ) ≫ ((k ▷ T') ≫ P' ≫ (T' ◁ kh)) = ((k ▷ T) ≫ P ≫ (T ◁ kh)) ≫ (ψ ▷ R) := by
  rw [whisker_exchange_assoc, reassoc_of% hP, ← whisker_exchange]
  simp only [Category.assoc]

/-- **The passages of a tensor product (pass `B`, then `A`) form a square with a map of the crossed objects** when
the passages of the factors do. -/
theorem tensorLeftMap_natural {A B Z Z' : C} {p : A ⊗ Z ⟶ Z ⊗ A} {q : B ⊗ Z ⟶ Z ⊗ B} {p' : A ⊗ Z' ⟶ Z' ⊗ A}
    {q' : B ⊗ Z' ⟶ Z' ⊗ B} {g : Z ⟶ Z'}
    (hp : (A ◁ g) ≫ p' = p ≫ (g ▷ A)) (hq : (B ◁ g) ≫ q' = q ≫ (g ▷ B)) :
    ((A ⊗ B) ◁ g) ≫ ((α_ A B Z').hom ≫ (A ◁ q') ≫ (α_ A Z' B).inv ≫ (p' ▷ B) ≫ (α_ Z' A B).hom) =
      ((α_ A B Z).hom ≫ (A ◁ q) ≫ (α_ A Z B).inv ≫ (p ▷ B) ≫ (α_ Z A B).hom) ≫ (g ▷ (A ⊗ B)) := by
  calc ((A ⊗ B) ◁ g) ≫ ((α_ A B Z').hom ≫ (A ◁ q') ≫ (α_ A Z' B).inv ≫ (p' ▷ B) ≫ (α_ Z' A B).hom)
      = (α_ A B Z).hom ≫ (A ◁ ((B ◁ g) ≫ q')) ≫ (α_ A Z' B).inv ≫ (p' ▷ B) ≫ (α_ Z' A B).hom := by
        monoidal
    _ = (α_ A B Z).hom ≫ (A ◁ q) ≫ (α_ A Z B).inv ≫ (((A ◁ g) ≫ p') ▷ B) ≫ (α_ Z' A B).hom := by
        rw [hq]
        monoidal
    _ = _ := by
        rw [hp]
        monoidal

end SymPlGH.Evaluation.Odd.Detectors
