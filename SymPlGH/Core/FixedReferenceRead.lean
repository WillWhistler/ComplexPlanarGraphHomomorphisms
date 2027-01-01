module

public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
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
# Conditioning by a fixed reference state

Feed the reference at the left input. Copies of the same state can
then be fed into consecutive diagrams and into two ordered tensor
factors, using its passage past the input of the first factor.
-/

@[expose] public section

namespace SymPlGH.FixedReference

open CategoryTheory MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- The ordered tensor of two states with their common unit input. -/
def pairState {R S : C} (p : 𝟙_ C ⟶ R) (q : 𝟙_ C ⟶ S) : 𝟙_ C ⟶ R ⊗ S :=
  (λ_ (𝟙_ C)).inv ≫ (p ⊗ₘ q)

/-- Insert a fixed state as the first input, leaving the host input in order. -/
def feed {R : C} (p : 𝟙_ C ⟶ R) (X : C) : X ⟶ R ⊗ X :=
  (λ_ X).inv ≫ p ▷ X

/-- Mix the middle two slots of the duplicated reference and the two
host inputs, using the original passage. -/
def distribute {R X U : C} (crossing : R ⊗ X ⟶ X ⊗ R) :
    (R ⊗ R) ⊗ (X ⊗ U) ⟶ (R ⊗ X) ⊗ (R ⊗ U) :=
  (α_ R R (X ⊗ U)).hom ≫
    R ◁ ((α_ R X U).inv ≫ (crossing ▷ U) ≫ (α_ X R U).hom) ≫
    (α_ R X (R ⊗ U)).inv

/-- Feeding the reference is natural. -/
@[reassoc]
theorem feed_natural {R X Y : C} (p : 𝟙_ C ⟶ R) (f : X ⟶ Y) :
    feed p X ≫ R ◁ f = f ≫ feed p Y := by
  unfold feed
  rw [Category.assoc, ← whisker_exchange, ← leftUnitor_inv_naturality_assoc]

/-- Feeding and then erasing the reference is the identity. -/
@[reassoc]
theorem feed_erase {R : C} (p : 𝟙_ C ⟶ R) (erase : R ⟶ 𝟙_ C)
    (normalized : p ≫ erase = 𝟙 _) (X : C) :
    feed p X ≫ (erase ▷ X) ≫ (λ_ X).hom = 𝟙 X := by
  unfold feed
  rw [Category.assoc, ← comp_whiskerRight_assoc, normalized, id_whiskerRight, Category.id_comp, Iso.inv_hom_id]

/-- Feeding a point and selecting gives the selected point. -/
theorem feed_point {R K : C} (p : 𝟙_ C ⟶ R) (select : R ⟶ K) :
    feed p (𝟙_ C) ≫ (ρ_ R).hom ≫ select = p ≫ select := by
  unfold feed
  rw [Category.assoc, rightUnitor_naturality_assoc, ← unitors_equal, Iso.inv_hom_id_assoc]

/-- A pair state followed by a tensor of morphisms is the pair state of the composites. -/
@[reassoc]
theorem pairState_comp_tensor {X Y U V : C}
    (p : 𝟙_ C ⟶ X) (q : 𝟙_ C ⟶ U) (f : X ⟶ Y) (g : U ⟶ V) :
    pairState p q ≫ (f ⊗ₘ g) = pairState (p ≫ f) (q ≫ g) := by
  unfold pairState
  rw [Category.assoc, tensorHom_comp_tensorHom]

/-- Feeding a state gives the pair state. -/
@[reassoc]
theorem state_feed {R X : C} (p : 𝟙_ C ⟶ R) (q : 𝟙_ C ⟶ X) :
    q ≫ feed p X = pairState p q := by
  unfold feed pairState
  rw [leftUnitor_inv_naturality_assoc, tensorHom_def']

/-- Erasing the left of a pair state recovers the right state. -/
@[reassoc]
theorem pairState_erase_left {R X : C} (p : 𝟙_ C ⟶ R) (q : 𝟙_ C ⟶ X)
    (erase : R ⟶ 𝟙_ C) (normalized : p ≫ erase = 𝟙 _) :
    pairState p q ≫ (erase ▷ X) ≫ (λ_ X).hom = q := by
  rw [← state_feed, Category.assoc q, feed_erase p erase normalized, Category.comp_id]

/-- Erasing the right of a pair state recovers the left state. -/
@[reassoc]
theorem pairState_erase_right {R X : C} (p : 𝟙_ C ⟶ R) (q : 𝟙_ C ⟶ X)
    (erase : X ⟶ 𝟙_ C) (normalized : q ≫ erase = 𝟙 _) :
    pairState p q ≫ (R ◁ erase) ≫ (ρ_ R).hom = p := by
  rw [← id_tensorHom, pairState_comp_tensor_assoc, normalized, Category.comp_id]
  rw [← state_feed, Category.id_comp]
  simpa only [Category.comp_id] using feed_point p (𝟙 R)

/-- Cross the right slot first, then the left slot. -/
def crossPair {R S X : C} (left : R ⊗ X ⟶ X ⊗ R) (right : S ⊗ X ⟶ X ⊗ S) :
    (R ⊗ S) ⊗ X ⟶ X ⊗ (R ⊗ S) :=
  (α_ R S X).hom ≫ R ◁ right ≫ (α_ R X S).inv ≫ left ▷ S ≫ (α_ X R S).hom

end SymPlGH.FixedReference
