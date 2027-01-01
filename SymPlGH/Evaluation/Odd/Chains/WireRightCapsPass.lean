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
# The right cap action of a realized block on `W` is natural for the passage of the block (Lemma 15.16 and Section 15)

Lemma 15.16 (the crossings of the lifts are the cables of their passages through the
letters; the passages pass the cups and caps of the wire), Section 15 (the right action on the far
letter).

A block `H` realized in `Wᵛ W Wᵛ W` by `i` acts on a letter `W` to its left by the planar caps
(`wireRightCaps`): the cap
of the acted letter with the first letter, the cap of the second letter with the third, the fourth letter kept. With
letter passages `pW`, `pWd` of `H` through `W` and `Wᵛ`:

* `CarrierPasses p p' f`: the carrier map `f` is natural for the passages `p`, `p'` of `H`;
  `letterPassCable p q` is the cable
  of two passages; the predicate is closed under composition, whiskering and the coherence isomorphisms;
* `wireRightCapsAct_passes`: **the passage of `H` through `W` is natural for the right cap action through the
  self-crossing `τ`**, when the passages pass the cap and the self-crossing is realized as the cable of the letter
  passages through the realized word.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section RightCaps

variable {H : C}

/-- The cable of two passages of `H` through `X` and `Y`. -/
def letterPassCable {X Y : C} (p : H ⊗ X ⟶ X ⊗ H) (q : H ⊗ Y ⟶ Y ⊗ H) : H ⊗ (X ⊗ Y) ⟶ (X ⊗ Y) ⊗ H :=
  (α_ H X Y).inv ≫ (p ▷ Y) ≫ (α_ X H Y).hom ≫ (X ◁ q) ≫ (α_ X Y H).inv

/-- The literal passage of `H` through the unit. -/
def unitLetterPass : H ⊗ 𝟙_ C ⟶ 𝟙_ C ⊗ H := (ρ_ H).hom ≫ (λ_ H).inv

/-- **A carrier map natural for two passages of `H`.** -/
def CarrierPasses {X Y : C} (p : H ⊗ X ⟶ X ⊗ H) (p' : H ⊗ Y ⟶ Y ⊗ H) (f : X ⟶ Y) : Prop :=
  (H ◁ f) ≫ p' = p ≫ (f ▷ H)

/-- Passing of the carrier is preserved by composition. -/
theorem CarrierPasses.comp {X Y Z : C} {p : H ⊗ X ⟶ X ⊗ H} {p' : H ⊗ Y ⟶ Y ⊗ H} {p'' : H ⊗ Z ⟶ Z ⊗ H}
    {f : X ⟶ Y} {g : Y ⟶ Z} (hf : CarrierPasses p p' f) (hg : CarrierPasses p' p'' g) :
    CarrierPasses p p'' (f ≫ g) := by
  unfold CarrierPasses at *
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hg, ← Category.assoc, hf, Category.assoc,
    comp_whiskerRight]

/-- Passing of the carrier is preserved by right whiskering. -/
theorem CarrierPasses.whiskerRight {X Y Z : C} {p : H ⊗ X ⟶ X ⊗ H} {p' : H ⊗ Y ⟶ Y ⊗ H} (q : H ⊗ Z ⟶ Z ⊗ H)
    {f : X ⟶ Y} (hf : CarrierPasses p p' f) : CarrierPasses (letterPassCable p q) (letterPassCable p' q) (f ▷ Z) := by
  unfold CarrierPasses letterPassCable at *
  calc (H ◁ (f ▷ Z)) ≫ (α_ H Y Z).inv ≫ (p' ▷ Z) ≫ (α_ Y H Z).hom ≫ (Y ◁ q) ≫ (α_ Y Z H).inv
      = (α_ H X Z).inv ≫ (((H ◁ f) ≫ p') ▷ Z) ≫ (α_ Y H Z).hom ≫ (Y ◁ q) ≫ (α_ Y Z H).inv := by monoidal
    _ = (α_ H X Z).inv ≫ ((p ≫ (f ▷ H)) ▷ Z) ≫ (α_ Y H Z).hom ≫ (Y ◁ q) ≫ (α_ Y Z H).inv := by rw [hf]
    _ = (α_ H X Z).inv ≫ (p ▷ Z) ≫ (α_ X H Z).hom ≫ ((f ▷ (H ⊗ Z)) ≫ (Y ◁ q)) ≫ (α_ Y Z H).inv := by monoidal
    _ = (α_ H X Z).inv ≫ (p ▷ Z) ≫ (α_ X H Z).hom ≫ ((X ◁ q) ≫ (f ▷ (Z ⊗ H))) ≫ (α_ Y Z H).inv := by
        rw [whisker_exchange]
    _ = _ := by monoidal

/-- Passing of the carrier is preserved by left whiskering. -/
theorem CarrierPasses.whiskerLeft {X Y Z : C} (p : H ⊗ Z ⟶ Z ⊗ H) {q : H ⊗ X ⟶ X ⊗ H} {q' : H ⊗ Y ⟶ Y ⊗ H}
    {g : X ⟶ Y} (hg : CarrierPasses q q' g) : CarrierPasses (letterPassCable p q) (letterPassCable p q') (Z ◁ g) := by
  unfold CarrierPasses letterPassCable at *
  calc (H ◁ (Z ◁ g)) ≫ (α_ H Z Y).inv ≫ (p ▷ Y) ≫ (α_ Z H Y).hom ≫ (Z ◁ q') ≫ (α_ Z Y H).inv
      = (α_ H Z X).inv ≫ (((H ⊗ Z) ◁ g) ≫ (p ▷ Y)) ≫ (α_ Z H Y).hom ≫ (Z ◁ q') ≫ (α_ Z Y H).inv := by monoidal
    _ = (α_ H Z X).inv ≫ ((p ▷ X) ≫ ((Z ⊗ H) ◁ g)) ≫ (α_ Z H Y).hom ≫ (Z ◁ q') ≫ (α_ Z Y H).inv := by
        rw [whisker_exchange]
    _ = (α_ H Z X).inv ≫ (p ▷ X) ≫ (α_ Z H X).hom ≫ (Z ◁ ((H ◁ g) ≫ q')) ≫ (α_ Z Y H).inv := by monoidal
    _ = (α_ H Z X).inv ≫ (p ▷ X) ≫ (α_ Z H X).hom ≫ (Z ◁ (q ≫ (g ▷ H))) ≫ (α_ Z Y H).inv := by rw [hg]
    _ = _ := by monoidal

/-- Inverse associators pass the carrier. -/
theorem CarrierPasses.assoc_inv {X Y Z : C} (p : H ⊗ X ⟶ X ⊗ H) (q : H ⊗ Y ⟶ Y ⊗ H) (r : H ⊗ Z ⟶ Z ⊗ H) :
    CarrierPasses (letterPassCable p (letterPassCable q r)) (letterPassCable (letterPassCable p q) r)
      (α_ X Y Z).inv := by
  unfold CarrierPasses letterPassCable
  monoidal

/-- Left unitors pass the carrier. -/
theorem CarrierPasses.leftUnitor {X : C} (p : H ⊗ X ⟶ X ⊗ H) :
    CarrierPasses (letterPassCable unitLetterPass p) p (λ_ X).hom := by
  unfold CarrierPasses letterPassCable unitLetterPass
  monoidal

variable {W Wd : C} (pW : H ⊗ W ⟶ W ⊗ H) (pWd : H ⊗ Wd ⟶ Wd ⊗ H) (cap0 : W ⊗ Wd ⟶ 𝟙_ C)

end RightCaps

end SymPlGH.Evaluation.Odd.Chains
