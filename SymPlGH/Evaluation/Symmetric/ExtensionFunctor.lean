module

public import SymPlGH.Evaluation.Symmetric.ExtensionCenter

/-!
# The central functor with the extras

See Lemma 16.4 and Theorem 13.16. Let `G` be a braided
central functor into the ranges of `F₁` whose half-braidings are the braiding, with every sector
passing the extras. Each sector, included in the ranges with the extras, is central there
(`extCenter`); this gives a braided central functor `extLift G` into the ranges with the extras,
whose central image is the inclusion of that of `G` on the nose. Two natural passages agreeing on
the included words agree (`braid_eq_of_words`); hence the half-braiding of the unit is the unitor
passage and that of a tensor product of sectors is the hexagon of the two.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces CodeOpeningData SymPlGH.CompactOpening

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {E : Word Unit → Word Unit → Type}
  {t : ∀ {X Y : Word Unit}, E X Y → Word.Mat F₁.dim X Y}

variable (Φ) in
/-- **Two natural passages that agree on the included words agree.** -/
theorem braid_eq_of_words {X : ExtRanges (extendAlphabet F₁ E t)} (b b' : ∀ U, X ⊗ U ≅ U ⊗ X)
    (hb : ∀ {U U'} (f : U ⟶ U'), (X ◁ f) ≫ (b U').hom = (b U).hom ≫ (f ▷ X))
    (hb' : ∀ {U U'} (f : U ⟶ U'), (X ◁ f) ≫ (b' U').hom = (b' U).hom ≫ (f ▷ X))
    (h : ∀ W, (b (extWord Φ E t W)).hom = (b' (extWord Φ E t W)).hom) (U : ExtRanges (extendAlphabet F₁ E t)) :
    (b U).hom = (b' U).hom := by
  have e : ∀ c : ∀ U, X ⊗ U ≅ U ⊗ X,
      (∀ {U U'} (f : U ⟶ U'), (X ◁ f) ≫ (c U').hom = (c U).hom ≫ (f ▷ X)) →
      (c U).hom = (X ◁ toExtWord Φ E t U) ≫ (c (extWord Φ E t U.obj.X.word)).hom ≫ (fromExtWord Φ E t U ▷ X) := by
    intro c hc
    rw [reassoc_of% (hc (toExtWord Φ E t U)), ← comp_whiskerRight, toExtWord_fromExtWord, id_whiskerRight,
      Category.comp_id]
  rw [e b hb, e b' hb', h]

/-- The half-braiding of the unit is the unitor passage. -/
theorem extBraid_unit (U : ExtRanges (extendAlphabet F₁ E t)) :
    (extBraid (passesExtras_unit (Φ := Φ) (E := E) (t := t)) U).hom = (λ_ U).hom ≫ (ρ_ U).inv :=
  braid_eq_of_words Φ (extBraid (passesExtras_unit (Φ := Φ) (E := E) (t := t)))
    (fun U => λ_ U ≪≫ (ρ_ U).symm)
    (fun f => extBraid_natural _ f) (fun f => passes_unit f)
    (fun W => by rw [extBraid_word, inclPassage_unit]; rfl) U

/-- The half-braiding of the extended central object at a range is the extended braiding of that
    range. -/
theorem extCenter_β {Y : Φ.Ranges} (hY : PassesExtras (Φ := Φ) (E := E) (t := t) Y)
    (U : ExtRanges (extendAlphabet F₁ E t)) : (extCenter hY).2.β U = extBraid hY U := rfl

/-- The half-braiding of a tensor product is the hexagon of the two. -/
theorem extBraid_tensor {Y Y' : Φ.Ranges} (hY : PassesExtras (Φ := Φ) (E := E) (t := t) Y)
    (hY' : PassesExtras (Φ := Φ) (E := E) (t := t) Y') (U : ExtRanges (extendAlphabet F₁ E t)) :
    (extBraid (passesExtras_tensor hY hY') U).hom =
      (leftTensorPassage (extBraid hY U) (extBraid hY' U)).hom :=
  braid_eq_of_words Φ (extBraid (passesExtras_tensor hY hY'))
    (fun U => leftTensorPassage (extBraid hY U) (extBraid hY' U))
    (fun f => extBraid_natural _ f)
    (fun f => passes_leftTensor (extBraid_natural hY f) (extBraid_natural hY' f))
    (fun W => by rw [extBraid_word, inclPassage_leftTensor, extBraid_word, extBraid_word]) U

section Lift

variable {S : Type*} [Category S] [MonoidalCategory S] [BraidedCategory S]
  (G : S ⥤ Center Φ.Ranges) [G.Braided]
  (hG : ∀ A, PassesExtras (Φ := Φ) (E := E) (t := t) ((centralImage G).obj A))

/-- **The central functor with the extras.** -/
def extLift : S ⥤ Center (ExtRanges (extendAlphabet F₁ E t)) where
  obj A := extCenter (hG A)
  map f := extCenterMap (hG _) (hG _) ((centralImage G).map f)
  map_id A := Center.ext _ _ (by
    change (rangeInclusion E t Φ).map ((centralImage G).map (𝟙 A)) = 𝟙 _
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id])
  map_comp f g := Center.ext _ _ (by
    change (rangeInclusion E t Φ).map ((centralImage G).map (f ≫ g)) =
      (rangeInclusion E t Φ).map ((centralImage G).map f) ≫
        (rangeInclusion E t Φ).map ((centralImage G).map g)
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp])

/-- The unit comparison of the central functor with the extras. -/
def extLiftε : 𝟙_ (Center (ExtRanges (extendAlphabet F₁ E t))) ⟶ (extLift G hG).obj (𝟙_ S) where
  f := (rangeInclusion E t Φ).map (Functor.LaxMonoidal.ε (centralImage G))
  comm U := by
    have h := (extCenterMap (passesExtras_unit (Φ := Φ) (E := E) (t := t)) (hG (𝟙_ S))
      (Functor.LaxMonoidal.ε (centralImage G))).comm U
    rw [extCenter_β, extCenter_β, extBraid_unit] at h
    rw [Center.tensorUnit_β]
    exact h

/-- The inverse unit comparison. -/
def extLiftη : (extLift G hG).obj (𝟙_ S) ⟶ 𝟙_ (Center (ExtRanges (extendAlphabet F₁ E t))) where
  f := (rangeInclusion E t Φ).map (Functor.OplaxMonoidal.η (centralImage G))
  comm U := by
    have h := (extCenterMap (hG (𝟙_ S)) (passesExtras_unit (Φ := Φ) (E := E) (t := t))
      (Functor.OplaxMonoidal.η (centralImage G))).comm U
    rw [extCenter_β, extCenter_β, extBraid_unit] at h
    rw [Center.tensorUnit_β]
    exact h

/-- The tensor comparison of the central functor with the extras. -/
def extLiftμ (A B : S) : (extLift G hG).obj A ⊗ (extLift G hG).obj B ⟶ (extLift G hG).obj (A ⊗ B) where
  f := (rangeInclusion E t Φ).map (Functor.LaxMonoidal.μ (centralImage G) A B)
  comm U := by
    have h := (extCenterMap (passesExtras_tensor (hG A) (hG B)) (hG (A ⊗ B))
      (Functor.LaxMonoidal.μ (centralImage G) A B)).comm U
    rw [extCenter_β, extCenter_β, extBraid_tensor (hG A) (hG B)] at h
    exact h

/-- The inverse tensor comparison. -/
def extLiftδ (A B : S) : (extLift G hG).obj (A ⊗ B) ⟶ (extLift G hG).obj A ⊗ (extLift G hG).obj B where
  f := (rangeInclusion E t Φ).map (Functor.OplaxMonoidal.δ (centralImage G) A B)
  comm U := by
    have h := (extCenterMap (hG (A ⊗ B)) (passesExtras_tensor (hG A) (hG B))
      (Functor.OplaxMonoidal.δ (centralImage G) A B)).comm U
    rw [extCenter_β, extCenter_β, extBraid_tensor (hG A) (hG B)] at h
    exact h

end Lift

end SymPlGH.Evaluation.Symmetric
