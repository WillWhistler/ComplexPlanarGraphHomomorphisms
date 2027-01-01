module

public import SymPlGH.Evaluation.Symmetric.ExtensionFunctor

/-!
# The central functor with the extras is braided monoidal

See Lemma 16.4. The comparisons of the central functor with the extras
are the inclusions of those of `G` (`extLiftε`, `extLiftμ`), so its monoidal axioms are the
inclusions of those of the central image of `G` (`extLiftCoreMonoidal`). When the half-braidings of
`G` are the braiding, the half-braiding of a sector past an included sector is the included
braiding, and the functor is braided (`extLiftBraided`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces CodeOpeningData SymPlGH.CompactOpening

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {E : Word Unit → Word Unit → Type}
  {t : ∀ {X Y : Word Unit}, E X Y → Word.Mat F₁.dim X Y}

section Inclusion

variable (Φ E t)

/-- The range inclusion carries the right unitor to the right unitor. -/
theorem incl_rightUnitor_hom (X : Φ.Ranges) :
    (ρ_ ((rangeInclusion E t Φ).obj X)).hom = (rangeInclusion E t Φ).map (ρ_ X).hom :=
  ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _ rfl)

end Inclusion

variable {S : Type*} [Category S] [MonoidalCategory S] [BraidedCategory S]
  (G : S ⥤ Center Φ.Ranges) [G.Braided]
  (hG : ∀ A, PassesExtras (Φ := Φ) (E := E) (t := t) ((centralImage G).obj A))

/-- **The central functor with the extras is monoidal**, with the included comparisons. -/
@[instance_reducible]
def extLiftCoreMonoidal : (extLift G hG).CoreMonoidal where
  εIso :=
    { hom := extLiftε G hG
      inv := extLiftη G hG
      hom_inv_id := Center.ext _ _ (by
        change (rangeInclusion E t Φ).map (Functor.LaxMonoidal.ε (centralImage G)) ≫
          (rangeInclusion E t Φ).map (Functor.OplaxMonoidal.η (centralImage G)) = 𝟙 _
        rw [← CategoryTheory.Functor.map_comp, Functor.Monoidal.ε_η, CategoryTheory.Functor.map_id])
      inv_hom_id := Center.ext _ _ (by
        change (rangeInclusion E t Φ).map (Functor.OplaxMonoidal.η (centralImage G)) ≫
          (rangeInclusion E t Φ).map (Functor.LaxMonoidal.ε (centralImage G)) = 𝟙 _
        rw [← CategoryTheory.Functor.map_comp, Functor.Monoidal.η_ε, CategoryTheory.Functor.map_id]) }
  μIso A B :=
    { hom := extLiftμ G hG A B
      inv := extLiftδ G hG A B
      hom_inv_id := Center.ext _ _ (by
        change (rangeInclusion E t Φ).map (Functor.LaxMonoidal.μ (centralImage G) A B) ≫
          (rangeInclusion E t Φ).map (Functor.OplaxMonoidal.δ (centralImage G) A B) = 𝟙 _
        rw [← CategoryTheory.Functor.map_comp, Functor.Monoidal.μ_δ, CategoryTheory.Functor.map_id])
      inv_hom_id := Center.ext _ _ (by
        change (rangeInclusion E t Φ).map (Functor.OplaxMonoidal.δ (centralImage G) A B) ≫
          (rangeInclusion E t Φ).map (Functor.LaxMonoidal.μ (centralImage G) A B) = 𝟙 _
        rw [← CategoryTheory.Functor.map_comp, Functor.Monoidal.δ_μ, CategoryTheory.Functor.map_id]) }
  μIso_hom_natural_left {A B} f A' := Center.ext _ _ (by
    have h := congrArg (rangeInclusion E t Φ).map
      (Functor.LaxMonoidal.μ_natural_left (centralImage G) f A')
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, ← incl_whiskerRight] at h
    exact h)
  μIso_hom_natural_right {A B} A' f := Center.ext _ _ (by
    have h := congrArg (rangeInclusion E t Φ).map
      (Functor.LaxMonoidal.μ_natural_right (centralImage G) A' f)
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, ← incl_whiskerLeft] at h
    exact h)
  associativity A B C := Center.ext _ _ (by
    have h := congrArg (rangeInclusion E t Φ).map
      (Functor.LaxMonoidal.associativity (centralImage G) A B C)
    simp only [CategoryTheory.Functor.map_comp] at h
    rw [← incl_whiskerRight, ← incl_associator_hom, ← incl_whiskerLeft] at h
    exact h)
  left_unitality A := Center.ext _ _ (by
    have h := congrArg (rangeInclusion E t Φ).map
      (Functor.LaxMonoidal.left_unitality (centralImage G) A)
    simp only [CategoryTheory.Functor.map_comp] at h
    rw [← incl_leftUnitor_hom, ← incl_whiskerRight] at h
    exact h)
  right_unitality A := Center.ext _ _ (by
    have h := congrArg (rangeInclusion E t Φ).map
      (Functor.LaxMonoidal.right_unitality (centralImage G) A)
    simp only [CategoryTheory.Functor.map_comp] at h
    rw [← incl_rightUnitor_hom, ← incl_whiskerLeft] at h
    exact h)

section Braided

variable (hfwd : ∀ (A : S) (Z : Φ.Ranges),
  (centralPassage G A Z).hom = (β_ ((centralImage G).obj A) Z).hom)

include hfwd in
/-- The central image of a braided central functor whose half-braidings are the braiding is
braided. -/
theorem centralImage_braided (A B : S) :
    Functor.LaxMonoidal.μ (centralImage G) A B ≫ (centralImage G).map (β_ A B).hom =
      (β_ ((centralImage G).obj A) ((centralImage G).obj B)).hom ≫
        Functor.LaxMonoidal.μ (centralImage G) B A := by
  have h := congrArg Center.Hom.f (Functor.LaxBraided.braided (F := G) A B)
  rw [Center.comp_f, Center.comp_f] at h
  have hb : (β_ (G.obj A) (G.obj B)).hom.f = (centralPassage G A ((centralImage G).obj B)).hom := rfl
  rw [hb, hfwd] at h
  simp only [Functor.LaxMonoidal.comp_μ, Center.forget_μ, Center.forget_map, Functor.comp_map]
  erw [Category.id_comp, Category.id_comp]
  exact h

include hfwd in
/-- **The central functor with the extras is braided.** -/
@[instance_reducible]
def extLiftBraided : (extLift G hG).Braided :=
  letI := (extLiftCoreMonoidal G hG).toMonoidal
  { braided := fun A B => Center.ext _ _ (by
      have h := congrArg (rangeInclusion E t Φ).map (centralImage_braided G hfwd A B)
      rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at h
      change (rangeInclusion E t Φ).map (Functor.LaxMonoidal.μ (centralImage G) A B) ≫
          (rangeInclusion E t Φ).map ((centralImage G).map (β_ A B).hom) =
        (extBraid (hG A) ((rangeInclusion E t Φ).obj ((centralImage G).obj B))).hom ≫
          (rangeInclusion E t Φ).map (Functor.LaxMonoidal.μ (centralImage G) B A)
      rw [extBraid_incl]
      exact h) }

end Braided

end SymPlGH.Evaluation.Symmetric
