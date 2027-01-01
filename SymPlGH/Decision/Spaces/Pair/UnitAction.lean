module

public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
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
# The actions of an endomorphism of the unit

Lemma 43.6, the pair criterion: for a simple unit `o`, naturality at `o` gives `o Z = Z o` for a central
object, so no intermediate terms are lost. An endomorphism `o` of the unit acts on every object from the left
(`lact`) and from the right (`ract`). Both
actions are natural, they commute, the left action on `X ⊗ Y` acts on `X` and the right one on
`Y`, and between two factors the right action on the first is the left action on the second
(`whiskerLeft_lact`). An object with a natural passage through the unit that is the unitor
composite has equal left and right actions (`lact_eq_ract`).
-/

@[expose] public section

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory

universe u v

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] (o : 𝟙_ K ⟶ 𝟙_ K)

/-- The left action of `o`. -/
def lact (X : K) : X ⟶ X := (λ_ X).inv ≫ o ▷ X ≫ (λ_ X).hom

/-- The right action of `o`. -/
def ract (X : K) : X ⟶ X := (ρ_ X).inv ≫ X ◁ o ≫ (ρ_ X).hom

/-- The left action of a unit endomorphism is natural. -/
theorem lact_natural {X Y : K} (f : X ⟶ Y) : lact o X ≫ f = f ≫ lact o Y := by
  simp only [lact, Category.assoc]
  rw [← leftUnitor_naturality, ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]

/-- The right action of a unit endomorphism is natural. -/
theorem ract_natural {X Y : K} (f : X ⟶ Y) : ract o X ≫ f = f ≫ ract o Y := by
  simp only [ract, Category.assoc]
  rw [← rightUnitor_naturality, whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc]

/-- The left actions of two unit endomorphisms compose to the action of their composite. -/
theorem lact_comp (o' : 𝟙_ K ⟶ 𝟙_ K) (X : K) : lact o X ≫ lact o' X = lact (o ≫ o') X := by
  simp [lact]

/-- The right actions of two unit endomorphisms compose to the action of their composite. -/
theorem ract_comp (o' : 𝟙_ K ⟶ 𝟙_ K) (X : K) : ract o X ≫ ract o' X = ract (o ≫ o') X := by
  simp [ract]

/-- The left and right actions of a unit endomorphism commute. -/
theorem lact_ract (X : K) : lact o X ≫ ract o X = ract o X ≫ lact o X :=
  lact_natural o (ract o X)

/-- The left action on `X ⊗ Y` is the left action on `X` whiskered by `Y`. -/
theorem lact_tensor (X Y : K) : lact o (X ⊗ Y) = lact o X ▷ Y := by
  simp only [lact]; monoidal

/-- The right action on `X ⊗ Y` is `X` whiskered by the right action on `Y`. -/
theorem ract_tensor (X Y : K) : ract o (X ⊗ Y) = X ◁ ract o Y := by
  simp only [ract]; monoidal

/-- Whiskering the left action on `Y` by `X` is the right action on `X` whiskered by `Y`. -/
theorem whiskerLeft_lact (X Y : K) : X ◁ lact o Y = ract o X ▷ Y := by
  simp only [lact, ract]; monoidal

/-- The left action on the unit is the endomorphism itself. -/
theorem lact_unit : lact o (𝟙_ K) = o := by
  simp only [lact]
  rw [unitors_equal, unitors_inv_equal, rightUnitor_naturality, Iso.inv_hom_id_assoc]

/-- The right action on the unit is the endomorphism itself. -/
theorem ract_unit : ract o (𝟙_ K) = o := by
  simp only [ract]
  rw [← unitors_equal, ← unitors_inv_equal, leftUnitor_naturality, Iso.inv_hom_id_assoc]

/-- **Central objects have equal actions**: a passage through the unit that is natural at `o`
and equals the unitor composite. -/
theorem lact_eq_ract {X : K} (h : ∀ Y : K, X ⊗ Y ⟶ Y ⊗ X)
    (natural : X ◁ o ≫ h (𝟙_ K) = h (𝟙_ K) ≫ o ▷ X)
    (unit : h (𝟙_ K) = (ρ_ X).hom ≫ (λ_ X).inv) : lact o X = ract o X := by
  simp only [lact, ract]
  rw [unit] at natural
  have e := congrArg (fun k => (ρ_ X).inv ≫ k ≫ (λ_ X).hom) natural
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc] at e
  exact e.symm

end SymPlGH.Decision.Spaces.Pair
