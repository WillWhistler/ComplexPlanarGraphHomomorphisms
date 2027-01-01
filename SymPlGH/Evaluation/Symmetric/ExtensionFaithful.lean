module

public import SymPlGH.Evaluation.Symmetric.AmbientTrace
public import SymPlGH.Evaluation.Symmetric.CodeExtension
public import SymPlGH.Evaluation.Symmetric.ReadingComp

/-!
# No nonzero arrow of the ranges with the extras is null in the extended opening

See Lemma 17.16 and Section 17. An arrow `u` of the ranges with the extras, read in the extended
opening by its trivial-sector
representative, is null for a unit character only if it vanishes (`Extension.source_isNull_eq_zero`):
against the trace context of its source the sandwich of `u u*` is the source of the scalar `Tr (u u*)`
(`extRange_sand_trace`, `source_comp`, the whiskers and the dagger of sources), and a unit character
reads the source of a scalar as that scalar.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric.CodeOpeningData

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Tensor.Opening
open scoped Matrix ComplexOrder

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}
  {K : CodeOpeningData Φ Kin}

namespace Extension

variable (X : K.Extension)

attribute [local instance] Extension.openedMonoidal₂ monoidal_opened_preadditive monoidal_opened_linear

/-- The inclusion of the ranges with the extras into the extended opening. -/
abbrev ι₂ : X.Ambient ⥤ X.Opened₂ := CompactOpening.inclusion (centralImage X.J') K.fib

/-- The inclusion preserves adjoints. -/
theorem ι₂_adjoint {Y Z : X.Ambient} (u : Y ⟶ Z) :
    X.openedDagger₂.adjoint ((ι₂ X).map u) = (ι₂ X).map ((extRangeDagger (extendAlphabet F₁ X.E X.t)).adjoint u) :=
  DaggerFibre.daggerOpened_source X.daggerFibre' u

attribute [local instance] CompactOpening.inclusionMonoidal

/-- The second inclusion commutes with scalar multiplication of arrows. -/
theorem ι₂_smul {Y Z : X.Ambient} (z : ℂ) (f : Y ⟶ Z) : (ι₂ X).map (z • f) = z • (ι₂ X).map f :=
  source_smul z f

/-- The tensorator of the inclusion is the identity. -/
theorem ι₂_μ (Y Z : X.Ambient) : Functor.LaxMonoidal.μ (ι₂ X) Y Z = 𝟙 _ := rfl

/-- The inverse tensorator of the inclusion is the identity. -/
theorem ι₂_δ (Y Z : X.Ambient) : Functor.OplaxMonoidal.δ (ι₂ X) Y Z = 𝟙 _ := rfl

/-- The inclusion preserves right whiskering. -/
theorem ι₂_whiskerRight {Y Z : X.Ambient} (f : Y ⟶ Z) (W : X.Ambient) :
    (ι₂ X).map (f ▷ W) = (ι₂ X).map f ▷ (ι₂ X).obj W := by
  rw [Functor.Monoidal.map_whiskerRight, ι₂_δ, ι₂_μ]
  erw [Category.id_comp, Category.comp_id]

/-- The inclusion preserves left whiskering. -/
theorem ι₂_whiskerLeft (W : X.Ambient) {Y Z : X.Ambient} (f : Y ⟶ Z) :
    (ι₂ X).map (W ◁ f) = (ι₂ X).obj W ◁ (ι₂ X).map f := by
  rw [Functor.Monoidal.map_whiskerLeft, ι₂_δ, ι₂_μ]
  erw [Category.id_comp, Category.comp_id]

/-- The second inclusion carries the context of two objects around an endomorphism to the context
    of their images. -/
theorem ι₂_ctx (Z₁ Z₂ : X.Ambient) {Y : X.Ambient} (a : Y ⟶ Y) :
    ctx ((ι₂ X).obj Z₁) ((ι₂ X).obj Z₂) ((ι₂ X).map a) = (ι₂ X).map (ctx Z₁ Z₂ a) := by
  unfold ctx
  rw [ι₂_whiskerLeft, ι₂_whiskerRight]
  rfl

/-- The sandwich of the image of an endomorphism under the second inclusion is the image of its
    sandwich. -/
theorem sand_ι₂ (D₂ : LetterDuals (extendAlphabet F₁ X.E X.t)) (Y : X.Ambient) (a : Y ⟶ Y) :
    sand X.openedDagger₂ ((ι₂ X).obj (𝟙_ X.Ambient)) ((ι₂ X).obj (dualWordRange _ D₂ Y))
        ((ι₂ X).map (traceCtx _ D₂ Y)) ((ι₂ X).map a) =
      (ι₂ X).map (sand (extRangeDagger (extendAlphabet F₁ X.E X.t)) (𝟙_ X.Ambient) (dualWordRange _ D₂ Y)
        (traceCtx _ D₂ Y) a) := by
  unfold sand
  erw [ι₂_ctx, ι₂_adjoint, ← Functor.map_comp, ← Functor.map_comp]
  rfl

/-- **A nonzero arrow of the ranges with the extras is not null** in the extended opening for any unit
character. -/
theorem ι₂_isNull_eq_zero (D₁ : LetterDuals F₁) (c : UnitCharacter X.openedDagger₂) {Y Z : X.Ambient}
    (u : Y ⟶ Z) (h : IsNull ({c} : Set (UnitCharacter X.openedDagger₂)) ((ι₂ X).map u)) : u = 0 := by
  let D₂ := extendDuals X.E X.t D₁
  have hc := h ((ι₂ X).obj (𝟙_ X.Ambient)) ((ι₂ X).obj (dualWordRange _ D₂ Y)) ((ι₂ X).map (traceCtx _ D₂ Y)) c rfl
  erw [ι₂_adjoint, ← Functor.map_comp, sand_ι₂, extRange_sand_trace] at hc
  rw [ι₂_smul, CategoryTheory.Functor.map_id] at hc
  have h2 : ∀ t : ℂ, c.toFun (t • 𝟙 (𝟙_ X.Opened₂)) = t := fun t => by
    rw [c.map_smul, c.map_id, mul_one]
  have ht := (h2 _).symm.trans hc
  apply DaggerKaroubi.underlying_injective
  apply Obj.read_injective
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp ht

/-- The inclusion sends adjoints to adjoints. -/
theorem ι₂_map_adjoint {Y Z : X.Ambient} (f : Y ⟶ Z) :
    (ι₂ X).map ((extRangeDagger (extendAlphabet F₁ X.E X.t)).adjoint f) = X.openedDagger₂.adjoint ((ι₂ X).map f) :=
  (ι₂_adjoint X f).symm

/-- The tensor comparison isomorphisms of the second inclusion are unitary. -/
theorem ι₂_μIso_unitary (Y Z : X.Ambient) :
    X.openedDagger₂.adjoint (Functor.Monoidal.μIso (ι₂ X) Y Z).hom = (Functor.Monoidal.μIso (ι₂ X) Y Z).inv := by
  rw [Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv, ι₂_μ, ι₂_δ]
  exact X.openedDagger₂.adjoint_id _

/-- The unit comparison isomorphism of the second inclusion is unitary. -/
theorem ι₂_εIso_unitary :
    X.openedDagger₂.adjoint (Functor.Monoidal.εIso (ι₂ X)).hom = (Functor.Monoidal.εIso (ι₂ X)).inv := by
  rw [Functor.Monoidal.εIso_hom, Functor.Monoidal.εIso_inv]
  exact X.openedDagger₂.adjoint_id _

/-- **The inclusion of the ranges with the extras into the extended opening is faithful** when the
extended opening has a unit character. -/
theorem ι₂_map_eq_zero (D₁ : LetterDuals F₁) (c : UnitCharacter X.openedDagger₂) {Y Z : X.Ambient}
    (u : Y ⟶ Z) (h : (ι₂ X).map u = 0) : u = 0 := by
  refine ι₂_isNull_eq_zero X D₁ c u ?_
  rw [h]
  exact null_zero _

/-- **A reading in the ranges with the extras, read in the extended opening** (Lemma 17.16),
when the extended opening has a unit character. -/
def readingToOpened₂ (D₁ : LetterDuals F₁) (c : UnitCharacter X.openedDagger₂) {L : Type} {A : Alphabet L}
    (R : GeneratedReading (extRangeDagger (extendAlphabet F₁ X.E X.t)) A) : GeneratedReading X.openedDagger₂ A :=
  by
    refine R.comp (ι₂ X) ?_ ?_ ?_ ?_
    · intro Y Z f
      exact ι₂_map_adjoint X f
    · exact ι₂_μIso_unitary X
    · exact ι₂_εIso_unitary X
    · intro Y Z f h
      exact ι₂_map_eq_zero X D₁ c _ h

end Extension

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
