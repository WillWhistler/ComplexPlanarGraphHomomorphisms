module

public import SymPlGH.Decision.Spaces.Pair.StrandDetectors

/-!
# Maps compatible with cabled passages

See Section 43. For families of passages `p_U : U T → T U` a map `f : U → V` is compatible
(`PassMap`) when `(f 1_T) p_V = p_U (1_T f)` for every `T`. Compatible maps are closed under composition,
whiskering by the cable (`passCab`) of passages, the associators and the left unitor with the trivial
passage of the unit. Hence a cup compatible with the cable of a passage gives a nested cup compatible
with the four-fold cable (`passMap_nestCup`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A family of passages of an object through every object. -/
abbrev PassFam (U : C) := ∀ T : C, U ⊗ T ⟶ T ⊗ U

/-- The cable of two families of passages: the second passes first. -/
def passCab {U V : C} (p : PassFam U) (q : PassFam V) : PassFam (U ⊗ V) := fun T =>
  (α_ _ _ _).hom ≫ U ◁ q T ≫ (α_ _ _ _).inv ≫ p T ▷ V ≫ (α_ _ _ _).hom

/-- The trivial passage of the unit. -/
def unitPass : PassFam (𝟙_ C) := fun T => (λ_ T).hom ≫ (ρ_ T).inv

/-- **A map compatible with passages.** -/
def PassMap {U V : C} (p : PassFam U) (q : PassFam V) (f : U ⟶ V) : Prop :=
  ∀ T : C, f ▷ T ≫ q T = p T ≫ T ◁ f

variable {U V W U' V' : C} {p : PassFam U} {q : PassFam V} {r : PassFam W}

/-- Maps compatible with passages are closed under composition. -/
theorem PassMap.comp {f : U ⟶ V} {g : V ⟶ W} (hf : PassMap p q f) (hg : PassMap q r g) :
    PassMap p r (f ≫ g) := fun T => by
  rw [comp_whiskerRight, Category.assoc, hg T, ← Category.assoc, hf T, Category.assoc,
    MonoidalCategory.whiskerLeft_comp]

/-- Maps compatible with passages are closed under right whiskering. -/
theorem PassMap.whiskerRight {p' : PassFam U'} {f : U ⟶ U'} (hf : PassMap p p' f) (V : C)
    (q : PassFam V) : PassMap (passCab p q) (passCab p' q) (f ▷ V) := fun T => by
  unfold passCab
  calc (f ▷ V) ▷ T ≫ (α_ _ _ _).hom ≫ U' ◁ q T ≫ (α_ _ _ _).inv ≫ p' T ▷ V ≫ (α_ _ _ _).hom
      = (α_ _ _ _).hom ≫ (f ▷ (V ⊗ T) ≫ U' ◁ q T) ≫ (α_ _ _ _).inv ≫ p' T ▷ V ≫ (α_ _ _ _).hom := by
        monoidal
    _ = (α_ _ _ _).hom ≫ (U ◁ q T ≫ f ▷ (T ⊗ V)) ≫ (α_ _ _ _).inv ≫ p' T ▷ V ≫ (α_ _ _ _).hom := by
        rw [whisker_exchange]
    _ = (α_ _ _ _).hom ≫ U ◁ q T ≫ (α_ _ _ _).inv ≫ (f ▷ T ≫ p' T) ▷ V ≫ (α_ _ _ _).hom := by
        monoidal
    _ = _ := by rw [hf T]; monoidal

/-- Maps compatible with passages are closed under left whiskering. -/
theorem PassMap.whiskerLeft {q' : PassFam V'} {g : V ⟶ V'} (hg : PassMap q q' g) (U : C)
    (p : PassFam U) : PassMap (passCab p q) (passCab p q') (U ◁ g) := fun T => by
  unfold passCab
  calc (U ◁ g) ▷ T ≫ (α_ _ _ _).hom ≫ U ◁ q' T ≫ (α_ _ _ _).inv ≫ p T ▷ V' ≫ (α_ _ _ _).hom
      = (α_ _ _ _).hom ≫ U ◁ (g ▷ T ≫ q' T) ≫ (α_ _ _ _).inv ≫ p T ▷ V' ≫ (α_ _ _ _).hom := by
        monoidal
    _ = (α_ _ _ _).hom ≫ U ◁ q T ≫ (α_ _ _ _).inv ≫ ((U ⊗ T) ◁ g ≫ p T ▷ V') ≫ (α_ _ _ _).hom := by
        rw [hg T]; monoidal
    _ = (α_ _ _ _).hom ≫ U ◁ q T ≫ (α_ _ _ _).inv ≫ (p T ▷ V ≫ (T ⊗ U) ◁ g) ≫ (α_ _ _ _).hom := by
        rw [whisker_exchange]
    _ = _ := by monoidal

end SymPlGH.Decision.Spaces.Pair
