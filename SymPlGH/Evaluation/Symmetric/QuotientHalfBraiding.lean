module

public import SymPlGH.Evaluation.Symmetric.FermionBraidingIso
public import SymPlGH.Core.MonoidalCategoryQuotient

/-!
# Half-braidings pass to a monoidal quotient

See Lemma 17.16 (the half-braiding of the fermion on the orbit
quotient). On the quotient of a monoidal category by a congruence stable under both whiskerings,
the tensor, the whiskerings and the coherence isomorphisms are the images of the original ones, and every arrow is the
image of an arrow. So the image of a half-braiding is a half-braiding of the image (`quotientHalfBraiding`), and the
image of an arrow commuting with two half-braidings, and of a square satisfying the centre condition, keep these
properties (`quotient_central`, `quotientHalfBraiding_centre`). For a dagger on the quotient that is the image of the
dagger, unitarity passes (`quotientHalfBraiding_unitary`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace CategoryTheory.Quotient

open MonoidalCategory SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (r : HomRel C) [stable : WhiskerStable r]

/-- The monoidal structure on `Quotient r`. -/
local instance quotientHBMonoidal : MonoidalCategory (Quotient r) := monoidalOfWhiskerStable r stable

local notation "q" => functor r

variable {X Y : C}

/-- **The image of a half-braiding in a monoidal quotient.** -/
def quotientHalfBraiding (b : HalfBraiding X) : HalfBraiding ((q).obj X) where
  β U := (q).mapIso (b.β U.as)
  monoidal U U' := by
    change (q).map (b.β (U.as ⊗ U'.as)).hom = (q).map (α_ X U.as U'.as).inv ≫ (q).map ((b.β U.as).hom ▷ U'.as) ≫
      (q).map (α_ U.as X U'.as).hom ≫ (q).map (U.as ◁ (b.β U'.as).hom) ≫ (q).map (α_ U.as U'.as X).inv
    rw [b.monoidal]
    simp only [Functor.map_comp]
  naturality {U U'} f := by
    obtain ⟨g, rfl⟩ := (q).map_surjective (X := U.as) (Y := U'.as) f
    change (q).map (X ◁ g) ≫ (q).map (b.β U'.as).hom = (q).map (b.β U.as).hom ≫ (q).map (g ▷ X)
    rw [← Functor.map_comp, ← Functor.map_comp, b.naturality]

/-- **An arrow commuting with two half-braidings has an image commuting with their images.** -/
theorem quotient_central {b : HalfBraiding X} {b' : HalfBraiding Y} {g : X ⟶ Y}
    (hg : ∀ U, (g ▷ U) ≫ (b'.β U).hom = (b.β U).hom ≫ (U ◁ g)) (U : Quotient r) :
    ((q).map g ▷ U) ≫ ((quotientHalfBraiding r b').β U).hom =
      ((quotientHalfBraiding r b).β U).hom ≫ (U ◁ (q).map g) := by
  change (q).map (g ▷ U.as) ≫ (q).map (b'.β U.as).hom = (q).map (b.β U.as).hom ≫ (q).map (U.as ◁ g)
  rw [← Functor.map_comp, ← Functor.map_comp, hg]

/-- **The centre condition of a square passes to the quotient.** -/
theorem quotientHalfBraiding_centre {f : C} {b : HalfBraiding f} {e : f ⊗ f ⟶ 𝟙_ C} (h : CentreCondition b e) :
    CentreCondition (quotientHalfBraiding r b) ((q).map e) := by
  intro U
  change (q).map (f ◁ (b.β U.as).hom) ≫ (q).map (α_ f U.as f).inv ≫ (q).map ((b.β U.as).hom ▷ f) ≫
      (q).map (α_ U.as f f).hom ≫ (q).map (U.as ◁ e) ≫ (q).map (ρ_ U.as).hom =
    (q).map (α_ f f U.as).inv ≫ (q).map (e ▷ U.as) ≫ (q).map (λ_ U.as).hom
  simp only [← Functor.map_comp]
  rw [h U.as]

/-- **The image of a unitary half-braiding is unitary** for a dagger on the quotient that is the image of the
dagger. -/
theorem quotientHalfBraiding_unitary_of {Dq : ∀ {A B : Quotient r}, (A ⟶ B) → (B ⟶ A)}
    {D : ∀ {A B : C}, (A ⟶ B) → (B ⟶ A)} (hD : ∀ {A B : C} (g : A ⟶ B), Dq ((q).map g) = (q).map (D g))
    (b : HalfBraiding X) (hb : ∀ U, D (b.β U).hom = (b.β U).inv) (U : Quotient r) :
    Dq ((quotientHalfBraiding r b).β U).hom = ((quotientHalfBraiding r b).β U).inv := by
  change Dq ((q).map (b.β U.as).hom) = (q).map (b.β U.as).inv
  rw [hD, hb]

end CategoryTheory.Quotient
