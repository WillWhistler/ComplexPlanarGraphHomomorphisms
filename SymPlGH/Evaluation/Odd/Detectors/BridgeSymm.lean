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
# The symmetry of two crossings through their bridges to symmetric crossings (Section 15)

Lemma 15.16 (`c_(Y,X) c_(X,Y) = 1` for the lifts), Lemma 15.17 (the
crossings of the codes on their ranges are the crossings of the lifts).

Two crossings `c : W ⊗ W' ⟶ W' ⊗ W` and `c' : W' ⊗ W ⟶ W ⊗ W'`, cut by projections `E`, `E'` on both sides, are
the compressions along splittings `E = r ≫ ι`, `E' = r' ≫ ι'` (`ι ≫ r = 𝟙`) of two crossings `l`, `l'` of the split
objects. When `l` and `l'` are mutually inverse, so are the cut crossings on the ranges (`cut_symm_of_bridge`).
Mutually inverse crossings compressed to retracts `k ≫ k' = 𝟙` whose idempotents `k' ≫ k` they carry are mutually
inverse (`compress_symm`).

A crossing `c` cut by `E` at its input is bridged to a crossing `l` of the split object when
`(E ▷ T) ≫ c = (E ▷ T) ≫ (r ▷ T) ≫ l ≫ (T ◁ ι) ≫ (T ◁ E)`. Bridges pass to the unit and to tensor products of the
crossed objects with the crossings cabled factor after factor (`cutBridge_unit`, `cutBridge_tensor`), and a bridged
crossing is natural for every map for which `l` is (`natural_of_cutBridge`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory

variable {C : Type*} [Category C] [MonoidalCategory C]

section CutBridge

variable {X L : C} {E : X ⟶ X} {r : X ⟶ L} {ι : L ⟶ X}

/-- **The bridge of a crossing through a tensor product**, from the bridges through the factors: the cut crossings
and the bridged crossings both cabled factor after factor. -/
theorem cutBridge_tensor (hE : r ≫ ι = E) (hι : ι ≫ r = 𝟙 L) {T₁ T₂ : C} {c₁ : X ⊗ T₁ ⟶ T₁ ⊗ X}
    {c₂ : X ⊗ T₂ ⟶ T₂ ⊗ X} {l₁ : L ⊗ T₁ ⟶ T₁ ⊗ L} {l₂ : L ⊗ T₂ ⟶ T₂ ⊗ L}
    (h₁ : (E ▷ T₁) ≫ c₁ = (E ▷ T₁) ≫ (r ▷ T₁) ≫ l₁ ≫ (T₁ ◁ ι) ≫ (T₁ ◁ E))
    (h₂ : (E ▷ T₂) ≫ c₂ = (E ▷ T₂) ≫ (r ▷ T₂) ≫ l₂ ≫ (T₂ ◁ ι) ≫ (T₂ ◁ E)) :
    (E ▷ (T₁ ⊗ T₂)) ≫ ((α_ X T₁ T₂).inv ≫ (c₁ ▷ T₂) ≫ (α_ T₁ X T₂).hom ≫ (T₁ ◁ c₂) ≫ (α_ T₁ T₂ X).inv) =
      (E ▷ (T₁ ⊗ T₂)) ≫ (r ▷ (T₁ ⊗ T₂)) ≫
        ((α_ L T₁ T₂).inv ≫ (l₁ ▷ T₂) ≫ (α_ T₁ L T₂).hom ≫ (T₁ ◁ l₂) ≫ (α_ T₁ T₂ L).inv) ≫
          ((T₁ ⊗ T₂) ◁ ι) ≫ ((T₁ ⊗ T₂) ◁ E) := by
  have hιEr : ι ≫ E ≫ r = 𝟙 L := by
    rw [← hE]; simp only [Category.assoc]; rw [reassoc_of% hι, hι]
  calc (E ▷ (T₁ ⊗ T₂)) ≫ ((α_ X T₁ T₂).inv ≫ (c₁ ▷ T₂) ≫ (α_ T₁ X T₂).hom ≫ (T₁ ◁ c₂) ≫ (α_ T₁ T₂ X).inv)
      = (α_ X T₁ T₂).inv ≫ (((E ▷ T₁) ≫ c₁) ▷ T₂) ≫ (α_ T₁ X T₂).hom ≫ (T₁ ◁ c₂) ≫ (α_ T₁ T₂ X).inv := by
        monoidal
    _ = (α_ X T₁ T₂).inv ≫ (((E ▷ T₁) ≫ (r ▷ T₁) ≫ l₁ ≫ (T₁ ◁ ι)) ▷ T₂) ≫ (α_ T₁ X T₂).hom ≫
          (T₁ ◁ ((E ▷ T₂) ≫ c₂)) ≫ (α_ T₁ T₂ X).inv := by
        rw [h₁]
        monoidal
    _ = (α_ X T₁ T₂).inv ≫ (((E ▷ T₁) ≫ (r ▷ T₁) ≫ l₁) ▷ T₂) ≫ (α_ T₁ L T₂).hom ≫
          (T₁ ◁ (((ι ≫ E ≫ r) ▷ T₂) ≫ l₂ ≫ (T₂ ◁ ι) ≫ (T₂ ◁ E))) ≫ (α_ T₁ T₂ X).inv := by
        rw [h₂]
        monoidal
    _ = _ := by
        rw [hιEr, id_whiskerRight, Category.id_comp]
        monoidal

/-- **The bridge of a crossing through the unit**: the unitors, cut and bridged. -/
theorem cutBridge_unit (hE : r ≫ ι = E) (hι : ι ≫ r = 𝟙 L) :
    (E ▷ 𝟙_ C) ≫ ((ρ_ X).hom ≫ (λ_ X).inv) =
      (E ▷ 𝟙_ C) ≫ (r ▷ 𝟙_ C) ≫ ((ρ_ L).hom ≫ (λ_ L).inv) ≫ (𝟙_ C ◁ ι) ≫ (𝟙_ C ◁ E) := by
  have hEE : E ≫ r ≫ ι ≫ E = E := by
    rw [reassoc_of% hE, ← hE]
    simp only [Category.assoc]
    rw [reassoc_of% hι, reassoc_of% hι]
  rw [rightUnitor_naturality_assoc, ← comp_whiskerRight_assoc, Category.assoc, rightUnitor_naturality_assoc,
    ← leftUnitor_inv_naturality_assoc, ← leftUnitor_inv_naturality]
  simp only [Category.assoc]
  rw [reassoc_of% hEE]

end CutBridge

end SymPlGH.Evaluation.Odd.Detectors
