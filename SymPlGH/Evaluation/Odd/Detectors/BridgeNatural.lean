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
# Squares of bridged crossings (Lemma 15.17)

Two crossings `c`, `c'` through `T`, `T'`, cut by `E = r ≫ ι` at their inputs and bridged to crossings `l`, `l'` of
the split object, form a square with a map `ψ : T ⟶ T'` whenever `l` and `l'` do (`square_of_cutBridge`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory

variable {C : Type*} [Category C] [MonoidalCategory C] {X L : C} {E : X ⟶ X} {r : X ⟶ L} {ι : L ⟶ X}

/-- **Bridged crossings form a square with a map of the crossed objects** when the crossings they are bridged to
do. -/
theorem square_of_cutBridge {T T' : C} {c : X ⊗ T ⟶ T ⊗ X} {c' : X ⊗ T' ⟶ T' ⊗ X} {l : L ⊗ T ⟶ T ⊗ L}
    {l' : L ⊗ T' ⟶ T' ⊗ L}
    (hc : (E ▷ T) ≫ c = (E ▷ T) ≫ (r ▷ T) ≫ l ≫ (T ◁ ι) ≫ (T ◁ E))
    (hc' : (E ▷ T') ≫ c' = (E ▷ T') ≫ (r ▷ T') ≫ l' ≫ (T' ◁ ι) ≫ (T' ◁ E)) {ψ : T ⟶ T'}
    (hl : (L ◁ ψ) ≫ l' = l ≫ (ψ ▷ L)) :
    (X ◁ ψ) ≫ ((E ▷ T') ≫ c') = ((E ▷ T) ≫ c) ≫ (ψ ▷ X) := by
  rw [hc, hc']
  calc (X ◁ ψ) ≫ (E ▷ T') ≫ (r ▷ T') ≫ l' ≫ (T' ◁ ι) ≫ (T' ◁ E)
      = (E ▷ T) ≫ (r ▷ T) ≫ ((L ◁ ψ) ≫ l') ≫ (T' ◁ ι) ≫ (T' ◁ E) := by
        rw [whisker_exchange_assoc, whisker_exchange_assoc]
        simp only [Category.assoc]
    _ = (E ▷ T) ≫ (r ▷ T) ≫ l ≫ (T ◁ ι) ≫ (T ◁ E) ≫ (ψ ▷ X) := by
        rw [hl]
        simp only [Category.assoc]
        rw [← whisker_exchange_assoc, ← whisker_exchange]
    _ = _ := by simp only [Category.assoc]

end SymPlGH.Evaluation.Odd.Detectors
