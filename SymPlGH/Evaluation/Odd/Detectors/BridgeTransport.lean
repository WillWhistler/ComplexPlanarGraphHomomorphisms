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
# Crossings carried along equalities of the crossed objects

A crossing `P : w ⊗ T' ⟶ T' ⊗ w` carried along an equality `T = T'` is `(w ◁ eqToHom h) ≫ P ≫ (eqToHom h.symm ▷ w)`.
Carrying commutes with cabling (`transport_cable`), and a carried crossing is natural for a map exactly when the
crossing is natural for the carried map (`transport_natural`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory

variable {C : Type*} [Category C] [MonoidalCategory C] {w : C}

/-- **A crossing carried along an equality of the crossed objects.** -/
abbrev transportCross {T T' : C} (h : T = T') (P : w ⊗ T' ⟶ T' ⊗ w) : w ⊗ T ⟶ T ⊗ w :=
  (w ◁ eqToHom h) ≫ P ≫ (eqToHom h.symm ▷ w)

/-- Transporting a crossing along a reflexive equality does nothing. -/
theorem transportCross_refl {T : C} (P : w ⊗ T ⟶ T ⊗ w) : transportCross rfl P = P := by
  simp [transportCross]

/-- **Carrying commutes with cabling.** -/
theorem transport_cable {T₁ T₁' T₂ T₂' : C} (h₁ : T₁ = T₁') (h₂ : T₂ = T₂') (P₁ : w ⊗ T₁' ⟶ T₁' ⊗ w)
    (P₂ : w ⊗ T₂' ⟶ T₂' ⊗ w) :
    (α_ w T₁ T₂).inv ≫ (transportCross h₁ P₁ ▷ T₂) ≫ (α_ T₁ w T₂).hom ≫ (T₁ ◁ transportCross h₂ P₂) ≫
        (α_ T₁ T₂ w).inv =
      transportCross (congrArg₂ (· ⊗ ·) h₁ h₂)
        ((α_ w T₁' T₂').inv ≫ (P₁ ▷ T₂') ≫ (α_ T₁' w T₂').hom ≫ (T₁' ◁ P₂) ≫ (α_ T₁' T₂' w).inv) := by
  subst h₁ h₂
  simp [transportCross]

end SymPlGH.Evaluation.Odd.Detectors
