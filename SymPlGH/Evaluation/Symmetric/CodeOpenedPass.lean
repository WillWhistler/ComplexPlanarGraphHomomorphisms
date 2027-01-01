module

public import SymPlGH.Evaluation.Symmetric.CodeOpenedPoints
public import SymPlGH.Evaluation.Symmetric.OpenedPointsMap
public import SymPlGH.Evaluation.Symmetric.ExtensionFaithful
public import SymPlGH.Evaluation.Symmetric.CodeComponent

/-!
# The opened points of the code range pass its braiding, in the opening with the extras

See Theorem 17.5 and Section 17. The opened points of the code in the first opening, carried by the unitary code iso
to the code range `K = (V V, P_K)` (`CodeOpeningData.codeRangePoints`), pass the braiding of the first
opening literally, as every point of a braided category does (`passes_braiding`). The change of ambient to
the extended opening is a dagger tensor functor (`Extension.mapO_daggerTensor`), and carries these points
and their passage to the extended opening; along a unitary identification `v` of the code range with an
object `Z` of the ranges with the extras they are opened points of `Z` (`Extension.codePoints₂`) passing
the braiding of the code range carried along `v` (`Extension.codePoints₂_pass`). For a reading of an
alphabet with a code letter in the ranges with the extras whose passage of the code past the code is that
braiding, the opened points pass the reading of the passage literally in the extended opening
(`Extension.readingToOpened₂_codePass`), and in the component with the extras
(`readingToComponent₂_codePass`); the projection onto the component is a dagger tensor functor
(`toComponent₂_daggerTensor`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric.CodeOpeningData

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Tensor.Opening

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}
  (K : CodeOpeningData Φ Kin)

attribute [local instance] openedMonoidal monoidal_opened_preadditive monoidal_opened_linear openedBraided
  Extension.openedMonoidal₂ Extension.mapOMonoidal

/-- The code iso is unitary in the first opening. -/
theorem codeIso_opened_unitary :
    K.openedDagger.adjoint ((inclusion (centralImage K.J) K.fib).mapIso K.codeIso).hom =
      ((inclusion (centralImage K.J) K.fib).mapIso K.codeIso).inv :=
  (K.daggerFibre.daggerOpened_source K.codeIso.hom).trans
    (congrArg (source (I := centralImage K.J) (F := K.fib)) K.codeIso_unitary)

/-- The code range as an object of the first opening. -/
abbrev codeRangeOpened : K.Opened₁ := (inclusion (centralImage K.J) K.fib).obj (codeRange Φ Kin)

/-- **The opened points of the code range** in the first opening: the opened points of the code carried
by the unitary code iso. -/
def codeRangePoints : OpenedPoints K.openedDagger K.codeRangeOpened (Fintype.card K.Point) :=
  K.openedCodePoints.ofIso ((inclusion (centralImage K.J) K.fib).mapIso K.codeIso) K.codeIso_opened_unitary

/-- **The opened points of the code range pass the braiding of the first opening.** -/
theorem codeRangePoints_pass (i : Fin (Fintype.card K.Point)) :
    (K.codeRangePoints.pt i ▷ K.codeRangeOpened) ≫ (β_ K.codeRangeOpened K.codeRangeOpened).hom =
      (λ_ K.codeRangeOpened).hom ≫ (ρ_ K.codeRangeOpened).inv ≫ (K.codeRangeOpened ◁ K.codeRangePoints.pt i) :=
  passes_braiding (Q := K.Opened₁) (K.codeRangePoints.pt i)

namespace Extension

variable {K} (X : K.Extension)

/-- The unitor of the map of openings is the identity. -/
theorem mapO_ε : Functor.LaxMonoidal.ε X.mapO = 𝟙 _ :=
  (inclusion (centralImage X.J') K.fib).map_id _

/-- The inverse unitor of the map of openings is the identity. -/
theorem mapO_η : Functor.OplaxMonoidal.η X.mapO = 𝟙 _ :=
  (inclusion (centralImage X.J') K.fib).map_id _

/-- The map of openings preserves adjoints. -/
theorem mapO_map_adjoint {Y Z : K.Opened₁} (f : Y ⟶ Z) :
    X.mapO.map (K.openedDagger.adjoint f) = X.openedDagger₂.adjoint (X.mapO.map f) :=
  X.map_adjoint f

/-- The unitor of the map of openings is unitary. -/
theorem mapO_ε_unitary :
    X.openedDagger₂.adjoint (Functor.Monoidal.εIso X.mapO).hom = (Functor.Monoidal.εIso X.mapO).inv := by
  have h₁ : (Functor.Monoidal.εIso X.mapO).hom = 𝟙 _ := X.mapO_ε
  have h₂ : (Functor.Monoidal.εIso X.mapO).inv = 𝟙 _ := X.mapO_η
  rw [h₁, h₂]
  exact X.openedDagger₂.adjoint_id _

/-- The braiding of the code range in the first opening, carried to the extended opening, is the
included braiding of the code range. -/
theorem mapO_codeBraid :
    X.mapO.map (β_ K.codeRangeOpened K.codeRangeOpened).hom =
      (ι₂ X).map ((rangeInclusion X.E X.t Φ).map (β_ (codeRange Φ Kin) (codeRange Φ Kin)).hom) :=
  mapHom_source (rangeInclusion X.E X.t Φ) X.τ (β_ (codeRange Φ Kin) (codeRange Φ Kin)).hom

/-- The tensorator of the map of openings at the code range. -/
theorem mapO_μIso_hom :
    (Functor.Monoidal.μIso X.mapO K.codeRangeOpened K.codeRangeOpened).hom =
      (ι₂ X).map (Functor.Monoidal.μIso (rangeInclusion X.E X.t Φ) (codeRange Φ Kin) (codeRange Φ Kin)).hom :=
  rfl

/-- The inverse tensorator of the map of openings at the code range. -/
theorem mapO_μIso_inv :
    (Functor.Monoidal.μIso X.mapO K.codeRangeOpened K.codeRangeOpened).inv =
      (ι₂ X).map (Functor.Monoidal.μIso (rangeInclusion X.E X.t Φ) (codeRange Φ Kin) (codeRange Φ Kin)).inv :=
  rfl

attribute [local instance] CompactOpening.inclusionMonoidal in
/-- The inclusion preserves tensor products of maps. -/
theorem ι₂_tensorHom {Y Y' W W' : X.Ambient} (f : Y ⟶ Y') (g : W ⟶ W') :
    (ι₂ X).map (f ⊗ₘ g) = (ι₂ X).map f ⊗ₘ (ι₂ X).map g := by
  rw [Functor.Monoidal.map_tensor, ι₂_δ, ι₂_μ]
  erw [Category.id_comp, Category.comp_id]

variable {Z : X.Ambient} (v : (rangeInclusion X.E X.t Φ).obj (codeRange Φ Kin) ≅ Z)
  (hv : (extRangeDagger (extendAlphabet F₁ X.E X.t)).adjoint v.hom = v.inv)

/-- The braiding of the code range carried along `v`. -/
abbrev codeBraidAlong : Z ⊗ Z ⟶ Z ⊗ Z :=
  (v.inv ⊗ₘ v.inv) ≫
    ((Functor.Monoidal.μIso (rangeInclusion X.E X.t Φ) (codeRange Φ Kin) (codeRange Φ Kin)).hom ≫
      (rangeInclusion X.E X.t Φ).map (β_ (codeRange Φ Kin) (codeRange Φ Kin)).hom ≫
        (Functor.Monoidal.μIso (rangeInclusion X.E X.t Φ) (codeRange Φ Kin) (codeRange Φ Kin)).inv) ≫
    (v.hom ⊗ₘ v.hom)

set_option maxHeartbeats 800000 in
/-- The inclusion of the code braiding along an isomorphism. -/
theorem ι₂_codeBraidAlong :
    (ι₂ X).map (X.codeBraidAlong v) =
      ((ι₂ X).map v.inv ⊗ₘ (ι₂ X).map v.inv) ≫
        ((Functor.Monoidal.μIso X.mapO K.codeRangeOpened K.codeRangeOpened).hom ≫
          X.mapO.map (β_ K.codeRangeOpened K.codeRangeOpened).hom ≫
            (Functor.Monoidal.μIso X.mapO K.codeRangeOpened K.codeRangeOpened).inv) ≫
        ((ι₂ X).map v.hom ⊗ₘ (ι₂ X).map v.hom) := by
  simp only [codeBraidAlong, Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp, ι₂_tensorHom,
    ι₂_tensorHom, mapO_codeBraid, mapO_μIso_hom, mapO_μIso_inv]
  rfl

/-- **The opened points of the code range in the extended opening**, carried to an object of the ranges
with the extras along a unitary identification `v` with the code range. -/
def codePoints₂ : OpenedPoints X.openedDagger₂ ((ι₂ X).obj Z) (Fintype.card K.Point) :=
  (K.codeRangePoints.mapOf X.mapO X.mapO_map_adjoint X.mapO_ε_unitary).ofIso ((ι₂ X).mapIso v)
    ((ι₂_adjoint X v.hom).trans (congrArg (ι₂ X).map hv))

attribute [local instance] CompactOpening.inclusionMonoidal in
/-- The inclusion into the extended opening has identity tensor comparisons. -/
theorem ι₂_conj {Y Y' W W' : X.Ambient} (f : Y ⊗ Y' ⟶ W ⊗ W') :
    (Functor.Monoidal.μIso (ι₂ X) Y Y').hom ≫ (ι₂ X).map f ≫ (Functor.Monoidal.μIso (ι₂ X) W W').inv =
      (ι₂ X).map f := by
  rw [Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv, ι₂_μ, ι₂_δ]
  erw [Category.id_comp, Category.comp_id]

attribute [local instance] CompactOpening.inclusionMonoidal

set_option maxHeartbeats 2100000 in
/-- The opened points of the code range carried along `v` pass the braiding of the code range carried along `v`,
in the extended opening. -/
theorem codePoints₂_pass_braidAlong (i : Fin (Fintype.card K.Point)) :
    ((X.codePoints₂ v hv).pt i ▷ (ι₂ X).obj Z) ≫
      (((ι₂ X).map v.inv ⊗ₘ (ι₂ X).map v.inv) ≫
        ((Functor.Monoidal.μIso X.mapO K.codeRangeOpened K.codeRangeOpened).hom ≫
          X.mapO.map (β_ K.codeRangeOpened K.codeRangeOpened).hom ≫
            (Functor.Monoidal.μIso X.mapO K.codeRangeOpened K.codeRangeOpened).inv) ≫
        ((ι₂ X).map v.hom ⊗ₘ (ι₂ X).map v.hom)) =
      (λ_ ((ι₂ X).obj Z)).hom ≫ (ρ_ ((ι₂ X).obj Z)).inv ≫ ((ι₂ X).obj Z ◁ (X.codePoints₂ v hv).pt i) :=
  passes_iso _ _ (passes_map X.mapO (K.codeRangePoints.pt i) _ (K.codeRangePoints_pass i))
    ((ι₂ X).mapIso v) ((ι₂ X).mapIso v)

set_option maxHeartbeats 1800000 in
/-- **The opened points of the code range pass the reading of the passage of the code past the code
literally in the extended opening** (Theorem 17.5 and Section 17), for a reading in the ranges with the
extras whose passage of the code past the code is the braiding of the code range carried along `v`. -/
theorem readingToOpened₂_codePass (D₁ : LetterDuals F₁) (c : UnitCharacter X.openedDagger₂) {ι' : Type}
    {A : Alphabet (Option ι')} (R : GeneratedReading (extRangeDagger (extendAlphabet F₁ X.E X.t)) A)
    (v : (rangeInclusion X.E X.t Φ).obj (codeRange Φ Kin) ≅ R.w (.letter none))
    (hv : (extRangeDagger (extendAlphabet F₁ X.E X.t)).adjoint v.hom = v.inv)
    (g : A.homSpan (.tensor (.letter none) (.letter none)) (.tensor (.letter none) (.letter none)))
    (hg : (R.e (.letter none) (.letter none)).inv ≫ R.G g ≫ (R.e (.letter none) (.letter none)).hom =
      X.codeBraidAlong v) (i : Fin (Fintype.card K.Point)) :
    ((X.codePoints₂ v hv).pt i ▷ (X.readingToOpened₂ D₁ c R).w (.letter none)) ≫
        ((X.readingToOpened₂ D₁ c R).e (.letter none) (.letter none)).inv ≫ (X.readingToOpened₂ D₁ c R).G g ≫
          ((X.readingToOpened₂ D₁ c R).e (.letter none) (.letter none)).hom =
      (λ_ _).hom ≫ (ρ_ _).inv ≫ ((X.readingToOpened₂ D₁ c R).w (.letter none) ◁ (X.codePoints₂ v hv).pt i) := by
  have key : ((X.readingToOpened₂ D₁ c R).e (.letter none) (.letter none)).inv ≫
      (X.readingToOpened₂ D₁ c R).G g ≫ ((X.readingToOpened₂ D₁ c R).e (.letter none) (.letter none)).hom =
        (Functor.Monoidal.μIso (ι₂ X) (R.w (.letter none)) (R.w (.letter none))).hom ≫
          (ι₂ X).map (X.codeBraidAlong v) ≫
            (Functor.Monoidal.μIso (ι₂ X) (R.w (.letter none)) (R.w (.letter none))).inv := by
    change ((Functor.Monoidal.μIso (ι₂ X) (R.w (.letter none)) (R.w (.letter none))).hom ≫
        (ι₂ X).map (R.e (.letter none) (.letter none)).inv) ≫ (ι₂ X).map (R.G g) ≫
        ((ι₂ X).map (R.e (.letter none) (.letter none)).hom ≫
          (Functor.Monoidal.μIso (ι₂ X) (R.w (.letter none)) (R.w (.letter none))).inv) = _
    simp only [Category.assoc]
    rw [← Functor.map_comp_assoc (ι₂ X) (R.G g) (R.e (.letter none) (.letter none)).hom,
      ← Functor.map_comp_assoc (ι₂ X) (R.e (.letter none) (.letter none)).inv, hg]
  have F := X.codePoints₂_pass_braidAlong v hv i
  rw [← X.ι₂_codeBraidAlong v, ← X.ι₂_conj (X.codeBraidAlong v), ← key] at F
  exact F

end Extension

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
