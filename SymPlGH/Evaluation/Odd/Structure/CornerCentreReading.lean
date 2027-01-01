module

public import SymPlGH.Evaluation.Odd.Structure.RangeFrobeniusSep
public import SymPlGH.Evaluation.Odd.Fine.CentreDiagramRays

/-!
# The diagram `G` of the algebra of a corner, read on the uncompressed word (Lemmas 15.17 and 15.16)

Lemma 15.17 (the diagram `G = Z_J m_J (Z_J ⊗ Z_J) m_J^* Z_J` formed on `J`),
Lemma 15.16 (the super fibre on a simple component), Lemma 43.6 (compression to a corner).

For central letters `Z` of the self-adjoint ranges and a unit projection `o`:

* `cmpW_crossing`: the cabled half-braiding of a compressed word through itself is the compression of the cabled
  half-braiding;
* `sepMorW_cmpW`, `centreW_cmpW`: the separability projection and the diagram `G` formed with compressed maps are the
  compressions of those formed with the maps;
* `RangeFrobenius.cornerReading`: the reading of the endomorphisms of the algebra of a corner on the uncompressed word,
  `f ↦ ιᴴ f ι`, injective and multiplicative;
* `RangeFrobenius.cornerReading_centreDiagram`: **the reading of the diagram `G` of the algebra of a corner is the
  compression projection followed by the diagram `G` of the product, the unit and the cabled half-braiding of the
  word** (`centreW`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
  SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Odd.Fine

attribute [local instance] karoubiLinear SymPlGH.IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear Corner.monoidal
  SymPlGH.IdempotentCompletion.symmetric

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {o : 𝟙_ C ⟶ 𝟙_ C} [ho : Fact (UnitProj d o)]
  {Λ : Type} {D : Λ → TargetRanges d} (Z : CentralLetters D (DaggerKaroubi.monoidalDagger d))

/-- **The cabled half-braiding of a compressed word through itself is the compressed cabled half-braiding.** -/
theorem cmpW_crossing (W : Word Λ) :
    (cmpLetters o Z).crossing W (real (fun b => cmp o (D b)) W) =
      cmpW o (U := .tensor W W) (W := .tensor W W) (Z.crossing W (real D W)) := by
  apply ObjectProperty.hom_ext
  rw [cmpCrossing_hom, cmpW_hom]
  change _ = (wordι o W ⊗ₘ wordι o W) ≫ Z.crossing W (real D W) ≫
    (DaggerKaroubi.monoidalDagger d).adjoint (wordι o W ⊗ₘ wordι o W)
  have e : (wordι o W ▷ real D W) ≫ ((DaggerKaroubi.monoidalDagger d).adjoint (wordι o W) ⊗ₘ
      (DaggerKaroubi.monoidalDagger d).adjoint (wordι o W)) =
      (real (fun b => cmp o (D b)) W).obj ◁ (DaggerKaroubi.monoidalDagger d).adjoint (wordι o W) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, wordι_iso, Category.id_comp, id_tensorHom]
  rw [DaggerKaroubi.adjoint_tensor, MonoidalCategory.tensorHom_def (wordι o W) (wordι o W), Category.assoc,
    reassoc_of% (Z.crossing_natural W (wordι o W)), e]

include Z in
/-- **The separability projection formed with compressed maps is the compression of the separability projection.** -/
theorem sepMorW_cmpW {W : Word Λ} (m : real D W ⊗ real D W ⟶ real D W) (u : 𝟙_ (TargetRanges d) ⟶ real D W)
    (c : real D W ⊗ real D W ⟶ real D W ⊗ real D W) :
    sepMorW (Corner.dagger (d := d) (o := o)) (cmpW o (U := .tensor W W) (W := W) m)
        (cmpW o (U := .empty) (W := W) u) (cmpW o (U := .tensor W W) (W := .tensor W W) c) =
      cmpW o (U := W) (W := W) (sepMorW (DaggerKaroubi.monoidalDagger d) m u c) := by
  symm
  unfold sepMorW
  rw [cmpW_comp Z (U := W) (V := .tensor .empty W) (W := W),
    cmpW_comp Z (U := .tensor .empty W) (V := .tensor (.tensor W W) W) (W := W),
    cmpW_comp Z (U := .tensor (.tensor W W) W) (V := .tensor W (.tensor W W)) (W := W),
    cmpW_comp Z (U := .tensor W (.tensor W W)) (V := .tensor W W) (W := W),
    cmpW_leftUnitor_inv Z W, cmpW_whiskerRight (U := .empty) (W := .tensor W W) (u ≫ _) W,
    cmpW_comp Z (U := .empty) (V := W) (W := .tensor W W), cmpW_associator W W W,
    cmpW_whiskerLeft W (U := .tensor W W) (W := W) (c ≫ m),
    cmpW_comp Z (U := .tensor W W) (V := .tensor W W) (W := W)]
  erw [cmpW_adjoint]

include Z in
/-- **The diagram `G` formed with compressed maps is the compression of the diagram `G`.** -/
theorem centreW_cmpW {W : Word Λ} (m : real D W ⊗ real D W ⟶ real D W) (u : 𝟙_ (TargetRanges d) ⟶ real D W)
    (c : real D W ⊗ real D W ⟶ real D W ⊗ real D W) :
    centreW (Corner.dagger (d := d) (o := o)) (cmpW o (U := .tensor W W) (W := W) m)
        (cmpW o (U := .empty) (W := W) u) (cmpW o (U := .tensor W W) (W := .tensor W W) c) =
      cmpW o (U := W) (W := W) (centreW (DaggerKaroubi.monoidalDagger d) m u c) := by
  unfold centreW
  erw [sepMorW_cmpW Z, cmpW_adjoint]
  rw [← cmpW_tensorHom Z (U := W) (U' := W) (W := W)
    (W' := W), ← cmpW_comp Z (U := .tensor W W) (V := W) (W := W),
    ← cmpW_comp Z (U := .tensor W W) (V := .tensor W W) (W := W),
    ← cmpW_comp Z (U := W) (V := .tensor W W) (W := W), ← cmpW_comp Z (U := W) (V := W) (W := W)]

namespace RangeFrobenius

variable {W : Word Λ} (B : RangeFrobenius (DaggerKaroubi.monoidalDagger d) (real D W)) (he : IsCentral Z B.e)
  (hm : IsCentral Z (U := .tensor W W) (W := W) B.mul) (hu : IsCentral Z (U := .empty) (W := W) B.unit)

variable (o) in
/-- The underlying map of an endomorphism of the algebra of a corner, on the compressed word. -/
def cornerUnd (f : (B.cornerAlgebra o Z he hm hu).obj ⟶ (B.cornerAlgebra o Z he hm hu).obj) :
    (real (fun b => cmp o (D b)) W).obj ⟶ (real (fun b => cmp o (D b)) W).obj :=
  f.hom.f.hom.hom

/-- The underlying map on the uncompressed word is additive. -/
theorem cornerUnd_add (f g : (B.cornerAlgebra o Z he hm hu).obj ⟶ (B.cornerAlgebra o Z he hm hu).obj) :
    B.cornerUnd o Z he hm hu (f + g) = B.cornerUnd o Z he hm hu f + B.cornerUnd o Z he hm hu g := rfl

/-- The underlying map on the uncompressed word commutes with scalar multiplication. -/
theorem cornerUnd_smul (c : ℂ) (f : (B.cornerAlgebra o Z he hm hu).obj ⟶ (B.cornerAlgebra o Z he hm hu).obj) :
    B.cornerUnd o Z he hm hu (c • f) = c • B.cornerUnd o Z he hm hu f := rfl

/-- The underlying map on the uncompressed word preserves composition. -/
theorem cornerUnd_comp (f g : (B.cornerAlgebra o Z he hm hu).obj ⟶ (B.cornerAlgebra o Z he hm hu).obj) :
    B.cornerUnd o Z he hm hu (f ≫ g) = B.cornerUnd o Z he hm hu f ≫ B.cornerUnd o Z he hm hu g := rfl

/-- The underlying map on the uncompressed word is injective. -/
theorem cornerUnd_injective {f g : (B.cornerAlgebra o Z he hm hu).obj ⟶ (B.cornerAlgebra o Z he hm hu).obj}
    (h : B.cornerUnd o Z he hm hu f = B.cornerUnd o Z he hm hu g) : f = g := by
  apply ObjectProperty.hom_ext
  apply Karoubi.hom_ext
  apply WideSubcategory.hom_ext
  apply ObjectProperty.hom_ext
  exact h

variable (o) in
/-- **The reading of the endomorphisms of the algebra of a corner on the uncompressed word**: `f ↦ ιᴴ f ι`. -/
def cornerReading :
    ((B.cornerAlgebra o Z he hm hu).obj ⟶ (B.cornerAlgebra o Z he hm hu).obj) →ₗ[ℂ] (real D W ⟶ real D W) where
  toFun f := (DaggerKaroubi.monoidalDagger d).adjoint (wordι o W) ≫ B.cornerUnd o Z he hm hu f ≫ wordι o W
  map_add' f g := by
    rw [cornerUnd_add, Preadditive.add_comp, Preadditive.comp_add]
  map_smul' c f := by
    rw [cornerUnd_smul, Linear.smul_comp, Linear.comp_smul]
    rfl

/-- The corner reading of a map is its underlying map conjugated by the inclusion of the word. -/
theorem cornerReading_apply (f : (B.cornerAlgebra o Z he hm hu).obj ⟶ (B.cornerAlgebra o Z he hm hu).obj) :
    B.cornerReading o Z he hm hu f =
      (DaggerKaroubi.monoidalDagger d).adjoint (wordι o W) ≫ B.cornerUnd o Z he hm hu f ≫ wordι o W := rfl

/-- The reading of corner endomorphisms on the uncompressed word is injective. -/
theorem cornerReading_injective : Function.Injective (B.cornerReading o Z he hm hu) := by
  intro f g h
  apply B.cornerUnd_injective
  have h' := congrArg (fun x => wordι o W ≫ x ≫ (DaggerKaroubi.monoidalDagger d).adjoint (wordι o W)) h
  simp only [cornerReading_apply] at h'
  simp only [← Category.assoc, wordι_iso, Category.id_comp] at h'
  simp only [Category.assoc, wordι_iso, Category.comp_id] at h'
  exact h'

/-- The reading of corner endomorphisms is multiplicative. -/
theorem cornerReading_comp (f g : (B.cornerAlgebra o Z he hm hu).obj ⟶ (B.cornerAlgebra o Z he hm hu).obj) :
    B.cornerReading o Z he hm hu (f ≫ g) = B.cornerReading o Z he hm hu f ≫ B.cornerReading o Z he hm hu g := by
  simp only [cornerReading_apply, cornerUnd_comp, Category.assoc]
  rw [reassoc_of% (wordι_iso (o := o) (D := D) W)]

/-- **The reading of the diagram `G` of the algebra of a corner** is the compression projection followed by the
diagram `G` of the product, the unit and the cabled half-braiding of the word. -/
theorem cornerReading_centreDiagram :
    B.cornerReading o Z he hm hu (centreDiagram (B.cornerAlgebra o Z he hm hu)) =
      cproj o (real D W) ≫ centreW (DaggerKaroubi.monoidalDagger d) B.mul B.unit (Z.crossing W (real D W)) := by
  have h1 := RangeFrobenius.und_rFrob_centreDiagram ((B.compress (o := o) Z).toCentral (cmpLetters o Z)
    (isCentral_cmpW Z he) (isCentral_cmpW Z hm) (isCentral_cmpW Z hu))
  have h2 : (DaggerKaroubi.underlying (centralDagger (cmpLetters o Z)).toComplexDagger
      (centreDiagram (B.cornerAlgebra o Z he hm hu))).hom =
      centreW (Corner.dagger (d := d) (o := o)) (cmpW o (U := .tensor W W) (W := W) B.mul)
        (cmpW o (U := .empty) (W := W) B.unit) ((cmpLetters o Z).crossing W (real (fun b => cmp o (D b)) W)) :=
    congrArg (fun x => x.hom) h1
  rw [cmpW_crossing Z, centreW_cmpW Z] at h2
  have h3 : B.cornerUnd o Z he hm hu (centreDiagram (B.cornerAlgebra o Z he hm hu)) =
      (cmpW o (U := W) (W := W)
        (centreW (DaggerKaroubi.monoidalDagger d) B.mul B.unit (Z.crossing W (real D W)))).hom :=
    congrArg (fun x => x.hom) h2
  rw [cornerReading_apply, h3, cmpW_hom]
  simp only [← Category.assoc]
  rw [wordι_proj Z W]
  simp only [Category.assoc]
  rw [wordι_proj Z W, ← cproj_natural, ← Category.assoc, cproj_idem]

end RangeFrobenius

end SymPlGH.Evaluation.Odd.Structure
