module

public import SymPlGH.Evaluation.Ordinary.Palette.StatePaletteCutTags
public import SymPlGH.Evaluation.Ordinary.Palette.StateCutCentreFactors

/-!
# The centre factors of the tags of `A` at a selected orbit of the palette with the extras

Lemmas 17.15, 17.19 and 17.27 and Theorem 17.23,
Lemma 17.16.

In the ranges with the extras, the product and the unit of the strand read as the adjoint coordinate COPY and the unit
of the strand range, carried along the identification of the strand ranges (`stateAmbient_mulA`,
`stateAmbient_unitA`: identities of matrices). The palette with the extras reads the ranges through `ι₂`,
`toComponent₂` and `projectionIncl`. Each of them carries a product conjugated by a retraction to the conjugate of its
image (`μ_map_conj`), and the first two have identity comparisons. So the product of the strand in the palette is the
included product of the unit component, conjugated by the identifications of the strand ranges
(`statePalette_mulReadA`), and the unit is the included unit followed by the identification (`statePalette_unitReadA`).

The grade projectors of the unit component grade its product, by naturality and the tensor law
(`componentMulA_graded`). Carried to the palette by the tensor functors and conjugated (`gradedMul_map_of`,
`gradedMul_conj`), the scaled pins of the grade reader grade the product of the strand (`statePalette_gradedMulR`).
The indices of the opened points multiply as their grades: the group law is carried along the bijection `tagGrade`
(`gradeIdxMul`, with the neutral index and the inverses). The scaled pin of the neutral point fixes the unit
(`statePalette_unitNeutral`, from `P̂_0 η = η`). With the grade factors of `stateCut_gradeTagsA`, these are the
hypotheses of `stateCut_centreTags`, so the centre factors of the tags of `A` exist at a selected orbit
(`statePaletteCut_centreTags`), as products of the two families of neutral projections, which exist with their
properties (`statePaletteCut_centrePairs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Symmetric.CodeOpeningData SymPlGH.CompactOpening
open SymPlGH.Tensor.Opening SymPlGH.ComplexDagger SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter CompiledRoles TypedRecordTables)
open scoped Matrix Kronecker

/-! ## Generic: products carried by functors and conjugations, grade projectors -/

section Generic

universe u₁ v₁ u₂ v₂

/-- **A family grading a product is carried by a conjugation by a retraction**: if `μ'` is graded by `C`, the product
`(σ ⊗ σ) ≫ μ' ≫ τ` is graded by `σ ≫ C ≫ τ`, for `τ ≫ σ = 𝟙`. -/
theorem gradedMul_conj {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {X Y : C} (σ : X ⟶ Y) (τ : Y ⟶ X)
    (hτσ : τ ≫ σ = 𝟙 Y) (μ' : Y ⊗ Y ⟶ Y) {ι : Type*} (Cf : ι → (Y ⟶ Y)) (a b c : ι)
    (h : (Cf a ⊗ₘ Cf b) ≫ μ' ≫ Cf c = (Cf a ⊗ₘ Cf b) ≫ μ') :
    ((σ ≫ Cf a ≫ τ) ⊗ₘ (σ ≫ Cf b ≫ τ)) ≫ ((σ ⊗ₘ σ) ≫ μ' ≫ τ) ≫ (σ ≫ Cf c ≫ τ) =
      ((σ ≫ Cf a ≫ τ) ⊗ₘ (σ ≫ Cf b ≫ τ)) ≫ ((σ ⊗ₘ σ) ≫ μ' ≫ τ) := by
  have key : ((σ ≫ Cf a ≫ τ) ⊗ₘ (σ ≫ Cf b ≫ τ)) ≫ (σ ⊗ₘ σ) = (σ ⊗ₘ σ) ≫ (Cf a ⊗ₘ Cf b) := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    simp only [Category.assoc, hτσ, Category.comp_id]
  calc ((σ ≫ Cf a ≫ τ) ⊗ₘ (σ ≫ Cf b ≫ τ)) ≫ ((σ ⊗ₘ σ) ≫ μ' ≫ τ) ≫ (σ ≫ Cf c ≫ τ) =
      (((σ ≫ Cf a ≫ τ) ⊗ₘ (σ ≫ Cf b ≫ τ)) ≫ (σ ⊗ₘ σ)) ≫ μ' ≫ (τ ≫ σ) ≫ Cf c ≫ τ := by
        simp only [Category.assoc]
    _ = (σ ⊗ₘ σ) ≫ ((Cf a ⊗ₘ Cf b) ≫ μ' ≫ Cf c) ≫ τ := by
        rw [key, hτσ]
        simp only [Category.assoc, Category.id_comp]
    _ = (σ ⊗ₘ σ) ≫ ((Cf a ⊗ₘ Cf b) ≫ μ') ≫ τ := by rw [h]
    _ = ((σ ≫ Cf a ≫ τ) ⊗ₘ (σ ≫ Cf b ≫ τ)) ≫ ((σ ⊗ₘ σ) ≫ μ' ≫ τ) := by
        rw [← Category.assoc _ (σ ⊗ₘ σ), key]
        simp only [Category.assoc]

/-- **Grade projectors grade every product**: for natural grade projectors with the tensor law, the product of the
ranges of the projectors of `a` and `b` lies in the range of the projector of `a * b`. -/
theorem _root_.SymPlGH.CompactOpening.GradeProjectors.gradedMul_app {C : Type u₁} [Category.{v₁} C]
    [MonoidalCategory C] [Preadditive C] {Γ : Type} [Group Γ] [Fintype Γ] (Dg : GradeProjectors C Γ) {S : C}
    (μ : S ⊗ S ⟶ S) (a b : Γ) :
    ((Dg.projection a).app S ⊗ₘ (Dg.projection b).app S) ≫ μ ≫ (Dg.projection (a * b)).app S =
      ((Dg.projection a).app S ⊗ₘ (Dg.projection b).app S) ≫ μ := by
  have hn := (Dg.projection (a * b)).naturality μ
  simp only [Functor.id_map] at hn
  rw [hn, ← Category.assoc, Dg.tensor]

/-- **A tensor comparison carries a conjugated product**: after the comparison of a lax monoidal functor, the image of
`(a ⊗ a) ≫ u ≫ v` is the image of `u` after the comparison, conjugated by the images of `a` and `v`. -/
theorem μ_map_conj {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D]
    [MonoidalCategory D] (F : C ⥤ D) [F.LaxMonoidal] {X Y Z : C} (a : X ⟶ Y) (u : Y ⊗ Y ⟶ Z) (v : Z ⟶ X) :
    Functor.LaxMonoidal.μ F X X ≫ F.map ((a ⊗ₘ a) ≫ u ≫ v) =
      (F.map a ⊗ₘ F.map a) ≫ (Functor.LaxMonoidal.μ F Y Y ≫ F.map u) ≫ F.map v := by
  rw [F.map_comp, F.map_comp, ← Category.assoc (Functor.LaxMonoidal.μ F X X), ← Functor.LaxMonoidal.μ_natural]
  simp only [Category.assoc]

/-- **A conjugate of an endomorphism fixing a morphism fixes the conjugated morphism**: for `τ ≫ σ = 𝟙`, if
`u ≫ c = u` then `(u ≫ τ) ≫ σ ≫ c ≫ τ = u ≫ τ`. -/
theorem comp_conj_of_comp_eq {C : Type u₁} [Category.{v₁} C] {I X Y : C} (σ : X ⟶ Y) (τ : Y ⟶ X)
    (hτσ : τ ≫ σ = 𝟙 Y) (u : I ⟶ Y) (c : Y ⟶ Y) (h : u ≫ c = u) : (u ≫ τ) ≫ σ ≫ c ≫ τ = u ≫ τ := by
  rw [Category.assoc, ← Category.assoc τ σ, hτσ, Category.id_comp, ← Category.assoc, h]

end Generic

/-! ## The group law carried to the indices of a bijection onto a group -/

section GradeIndex

variable {Γ : Type*} [Group Γ] {ι : Type*} {f : ι → Γ} (hf : Function.Bijective f)

/-- **The product of two indices**: the index of the product of their values. -/
def gradeIdxMul (a b : ι) : ι := (Equiv.ofBijective f hf).symm (f a * f b)

/-- **The neutral index**: the index of the neutral element. -/
def gradeIdxOne : ι := (Equiv.ofBijective f hf).symm 1

/-- **The inverse index**: the index of the inverse of the value. -/
def gradeIdxInv (t : ι) : ι := (Equiv.ofBijective f hf).symm (f t)⁻¹

/-- The grade of a product index is the product of the grades. -/
theorem gradeIdxMul_apply (a b : ι) : f (gradeIdxMul hf a b) = f a * f b :=
  Equiv.ofBijective_apply_symm_apply f hf _

/-- The grade of the unit index is `1`. -/
theorem gradeIdxOne_apply : f (gradeIdxOne hf) = 1 :=
  Equiv.ofBijective_apply_symm_apply f hf _

/-- The grade of an inverse index is the inverse grade. -/
theorem gradeIdxInv_apply (t : ι) : f (gradeIdxInv hf t) = (f t)⁻¹ :=
  Equiv.ofBijective_apply_symm_apply f hf _

/-- The unit index is a left unit for index multiplication. -/
theorem gradeIdxMul_one_left (k : ι) : gradeIdxMul hf (gradeIdxOne hf) k = k :=
  hf.1 (by rw [gradeIdxMul_apply hf, gradeIdxOne_apply hf, one_mul])

/-- The unit index is a right unit for index multiplication. -/
theorem gradeIdxMul_one_right (k : ι) : gradeIdxMul hf k (gradeIdxOne hf) = k :=
  hf.1 (by rw [gradeIdxMul_apply hf, gradeIdxOne_apply hf, mul_one])
/-- The inverse index is a left inverse. -/
theorem gradeIdxMul_inv_left (t : ι) : gradeIdxMul hf (gradeIdxInv hf t) t = gradeIdxOne hf :=
  hf.1 (by rw [gradeIdxMul_apply hf, gradeIdxInv_apply hf, gradeIdxOne_apply hf, inv_mul_cancel])

/-- The inverse index is a right inverse. -/
theorem gradeIdxMul_inv_right (t : ι) : gradeIdxMul hf t (gradeIdxInv hf t) = gradeIdxOne hf :=
  hf.1 (by rw [gradeIdxMul_apply hf, gradeIdxInv_apply hf, gradeIdxOne_apply hf, mul_inv_cancel])


end GradeIndex

section Matrices

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- The reading of the product of the strand and the coproduct of the strand range carried along the identity: both
are the adjoint coordinate COPY. -/
theorem strandMul_read (s : Matrix α β ℂ) (hs : s * sᴴ = 1) (Cd : Matrix α (α × α) ℂ) :
    s * (sᴴ * Cd * (s ⊗ₖ s)) * (s ⊗ₖ s)ᴴ =
      (1 : Matrix α α ℂ) * Cd * ((1 : Matrix α α ℂ) ⊗ₖ (1 : Matrix α α ℂ)) *
        ((1 : Matrix α α ℂ) ⊗ₖ (1 : Matrix α α ℂ)) * ((1 : Matrix (α × α) (α × α) ℂ) * ((s ⊗ₖ s) * (s ⊗ₖ s)ᴴ)) := by
  have hss : (s ⊗ₖ s) * (s ⊗ₖ s)ᴴ = 1 := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hs, Matrix.one_kronecker_one]
  have e : s * (sᴴ * Cd * (s ⊗ₖ s)) * (s ⊗ₖ s)ᴴ = (s * sᴴ) * Cd * ((s ⊗ₖ s) * (s ⊗ₖ s)ᴴ) := by
    simp only [Matrix.mul_assoc]
  rw [e, hss, hs, Matrix.one_kronecker_one]
  simp only [Matrix.one_mul, Matrix.mul_one]

/-- The reading of the unit of the strand and the unit of the strand range carried along the identity: both are the
vector of ones. -/
theorem strandUnit_read (s : Matrix α β ℂ) (hs : s * sᴴ = 1) (u : Matrix α Unit ℂ) :
    s * (sᴴ * u * (1 : Matrix Unit Unit ℂ)) * (1 : Matrix Unit Unit ℂ)ᴴ =
      (1 : Matrix α α ℂ) * u * (1 : Matrix Unit Unit ℂ) *
        ((1 : Matrix Unit Unit ℂ) * ((1 : Matrix Unit Unit ℂ) * (1 : Matrix Unit Unit ℂ)ᴴ)) := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hs]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.conjTranspose_one]

end Matrices

section Ambient

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))
  {Φ : TypedFamily (liftAlph L P.hdiag P.frt)}

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))

/-- **The product of the strand reads as the coproduct of the strand range carried along the identification of the
strand ranges** (Lemma 17.16, the restricted COPY product): in the ranges with the extras, the reading of COPY† on the
strand is the included adjoint of the coordinate COPY of the strand range. -/
theorem stateAmbient_mulA
    (mem : copyMatrix (Fin ((liftAlph L P.hdiag P.frt).dim ())) ∈
      (liftAlph L P.hdiag P.frt).homSpan (.letter ()) (.tensor (.letter ()) (.letter ()))) :
    (stateAmbientReading P words).G (stateMulA P words) =
      ((stateAmbientReading P words).e αA αA).hom ≫
        ((strandRangeIso (Φ := Φ) P words).inv ⊗ₘ (strandRangeIso (Φ := Φ) P words).inv) ≫
        (Functor.Monoidal.μIso (rangeInclusion (LineExtra P words) (lineExtraMat P words) Φ)
          Φ.strandRange Φ.strandRange).hom ≫
        (rangeInclusion (LineExtra P words) (lineExtraMat P words) Φ).map
          (Φ.rangeDagger.adjoint (strandCopy Φ mem)) ≫
        (strandRangeIso (Φ := Φ) P words).hom := by
  apply ObjectProperty.hom_ext
  apply Karoubi.hom_ext
  apply Obj.read_injective
  exact strandMul_read (stateIota P words (some CompiledLetter.even)) (stateIota_even_unitary P words) _

/-- **The unit of the strand reads as the unit of the strand range carried along the identification of the strand
ranges.** -/
theorem stateAmbient_unitA
    (umem : (fun (_ : Fin ((liftAlph L P.hdiag P.frt).dim ())) (_ : Unit) => (1 : ℂ)) ∈
      (liftAlph L P.hdiag P.frt).homSpan .empty (.letter ())) :
    (stateAmbientReading P words).G (stateUnitA P words) =
      (stateAmbientReading P words).e₀.hom ≫
        (Functor.Monoidal.εIso (rangeInclusion (LineExtra P words) (lineExtraMat P words) Φ)).hom ≫
        (rangeInclusion (LineExtra P words) (lineExtraMat P words) Φ).map (strandUnit Φ umem) ≫
        (strandRangeIso (Φ := Φ) P words).hom := by
  apply ObjectProperty.hom_ext
  apply Karoubi.hom_ext
  apply Obj.read_injective
  exact strandUnit_read (stateIota P words (some CompiledLetter.even)) (stateIota_even_unitary P words) _

end Ambient

section PaletteChain

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))
  {Φ : TypedFamily (liftAlph L P.hdiag P.frt)} {Kin : Structural.CodeOpeningInput Φ.passage}
  (Kc : CodeOpeningData Φ Kin)
  (hG : ∀ A, PassesExtras (Φ := Φ) (E := LineExtra P words) (t := lineExtraMat P words)
    ((centralImage Kc.J).obj A))
  (char : letI := (Kc.extensionOfPassing (LineExtra P words) (lineExtraMat P words) hG).openedMonoidal₂
      UnitCharacter (Kc.extensionOfPassing (LineExtra P words) (lineExtraMat P words) hG).openedDagger₂)
  (D₁ : LetterDuals (liftAlph L P.hdiag P.frt))

attribute [local instance] openedMonoidal monoidal_opened_preadditive monoidal_opened_linear openedBraided
  openedRightRigid Extension.openedMonoidal₂ Extension.mapOMonoidal
attribute [local instance] component_congruence component_whisker_stable componentPreadditive componentLinear
  componentMonoidal componentBraided component_monoidal_preadditive component_monoidal_linear
  componentRightRigid componentLeftRigid
attribute [local instance] extended_congruence nullRel_whiskerStable component₂Preadditive
  component₂Linear component₂Monoidal component₂MonoidalPreadditive component₂MonoidalLinear
  to_component₂additive to_component₂linear toComponent₂Monoidal
attribute [local instance] IdempotentCompletion.monoidal IdempotentCompletion.braided karoubiLinear
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear
attribute [local instance] paletteProjectionMonoidal palette₂ProjectionMonoidal paletteInclusionMonoidal
attribute [local instance] projectionInclMonoidal toExtComponentMonoidal CompactOpening.inclusionMonoidal

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))
local notation "χ" => stateDatum P words Kc hG char

set_option quotPrecheck false in
local notation "Jχ" => Extension.ι₂ (stateDatum P words Kc hG char).ext
set_option quotPrecheck false in
local notation "Tχ" => toComponent₂ (stateDatum P words Kc hG char)
set_option quotPrecheck false in
local notation "pIχ" => projectionIncl (component₂Dagger (stateDatum P words Kc hG char))
set_option quotPrecheck false in
local notation "rIχ" => rangeInclusion (LineExtra P words) (lineExtraMat P words) Φ
set_option quotPrecheck false in
local notation "sRχ" => strandRangeIso (Φ := Φ) P words
set_option quotPrecheck false in
local notation "Raχ" => stateAmbientReading P words

/-- **The product of the strand in a unit component**: the adjoint of the coordinate COPY of the strand range. -/
abbrev componentMulA (G : Kc.OpenedGrades χ) :=
  (Kc.componentDagger χ).adjoint (Kc.inComponent χ (strandCopy Φ G.copy_mem))

/-- **The unit of the strand in a unit component**: the unit of the strand range. -/
abbrev componentUnitA (G : Kc.OpenedGrades χ) :=
  Kc.inComponent χ (strandUnit Φ G.unit_mem)

set_option maxHeartbeats 1600000 in
/-- **The product of the strand in the palette with the extras** is the included product of the strand in the unit
component, conjugated by the identifications of the strand ranges. -/
theorem statePalette_mulReadA (G : Kc.OpenedGrades χ) :
    mulReadA P words (statePaletteReading P words Kc hG char D₁) =
      (stateStrandIn P words Kc hG char ⊗ₘ stateStrandIn P words Kc hG char) ≫
        (Functor.LaxMonoidal.μ pIχ ((toExtComponent χ).obj ((toComponent χ).obj Kc.openedStrand))
            ((toExtComponent χ).obj ((toComponent χ).obj Kc.openedStrand)) ≫
          (pIχ).map ((toExtComponent χ).map (componentMulA P words Kc hG char G))) ≫
        stateStrandOut P words Kc hG char := by
  have h1 : mulReadA P words (statePaletteReading P words Kc hG char D₁) =
      Functor.LaxMonoidal.μ pIχ ((stateComponentReading P words Kc hG char D₁).w αA)
          ((stateComponentReading P words Kc hG char D₁).w αA) ≫
        (pIχ).map (mulReadA P words (stateComponentReading P words Kc hG char D₁)) := by
    unfold mulReadA
    rw [Functor.map_comp, ← Category.assoc]
    rfl
  have h2 : mulReadA P words (stateComponentReading P words Kc hG char D₁) =
      Functor.LaxMonoidal.μ Tχ ((Extension.readingToOpened₂ (χ).ext D₁ (χ).char Raχ).w αA)
          ((Extension.readingToOpened₂ (χ).ext D₁ (χ).char Raχ).w αA) ≫
        (Tχ).map (mulReadA P words (Extension.readingToOpened₂ (χ).ext D₁ (χ).char Raχ)) := by
    unfold mulReadA
    rw [Functor.map_comp, ← Category.assoc]
    rfl
  have h3 : mulReadA P words (Extension.readingToOpened₂ (χ).ext D₁ (χ).char Raχ) =
      Functor.LaxMonoidal.μ Jχ ((Raχ).w αA) ((Raχ).w αA) ≫ (Jχ).map (mulReadA P words Raχ) :=
    (Category.assoc (Functor.LaxMonoidal.μ Jχ ((Raχ).w αA) ((Raχ).w αA)) ((Jχ).map ((Raχ).e αA αA).inv)
      ((Jχ).map ((Raχ).G (stateMulA P words)))).trans
      (congrArg (Functor.LaxMonoidal.μ Jχ ((Raχ).w αA) ((Raχ).w αA) ≫ ·)
        ((Jχ).map_comp ((Raχ).e αA αA).inv ((Raχ).G (stateMulA P words))).symm)
  have h4 : mulReadA P words Raχ =
      ((sRχ).inv ⊗ₘ (sRχ).inv) ≫ (rIχ).map (Φ.rangeDagger.adjoint (strandCopy Φ G.copy_mem)) ≫ (sRχ).hom := by
    unfold mulReadA
    rw [stateAmbient_mulA P words G.copy_mem, Iso.inv_hom_id_assoc]
    exact congrArg (((sRχ).inv ⊗ₘ (sRχ).inv) ≫ ·) (Category.id_comp _)
  have hJ : mulReadA P words (Extension.readingToOpened₂ (χ).ext D₁ (χ).char Raχ) =
      ((Jχ).map (sRχ).inv ⊗ₘ (Jχ).map (sRχ).inv) ≫
        (Jχ).map ((rIχ).map (Φ.rangeDagger.adjoint (strandCopy Φ G.copy_mem))) ≫ (Jχ).map (sRχ).hom :=
    ((h3.trans (congrArg (fun x => Functor.LaxMonoidal.μ Jχ ((Raχ).w αA) ((Raχ).w αA) ≫ (Jχ).map x) h4)).trans
      (μ_map_conj Jχ (sRχ).inv ((rIχ).map (Φ.rangeDagger.adjoint (strandCopy Φ G.copy_mem))) (sRχ).hom)).trans
      (congrArg (fun x => ((Jχ).map (sRχ).inv ⊗ₘ (Jχ).map (sRχ).inv) ≫ x ≫ (Jχ).map (sRχ).hom)
        (Category.id_comp ((Jχ).map ((rIχ).map (Φ.rangeDagger.adjoint (strandCopy Φ G.copy_mem))))))
  have hT : mulReadA P words (stateComponentReading P words Kc hG char D₁) =
      ((Tχ).map ((Jχ).map (sRχ).inv) ⊗ₘ (Tχ).map ((Jχ).map (sRχ).inv)) ≫
        (Tχ).map ((Jχ).map ((rIχ).map (Φ.rangeDagger.adjoint (strandCopy Φ G.copy_mem)))) ≫
          (Tχ).map ((Jχ).map (sRχ).hom) :=
    ((h2.trans (congrArg (fun x => Functor.LaxMonoidal.μ Tχ
        ((Extension.readingToOpened₂ (χ).ext D₁ (χ).char Raχ).w αA)
        ((Extension.readingToOpened₂ (χ).ext D₁ (χ).char Raχ).w αA) ≫ (Tχ).map x) hJ)).trans
      (μ_map_conj Tχ ((Jχ).map (sRχ).inv)
        ((Jχ).map ((rIχ).map (Φ.rangeDagger.adjoint (strandCopy Φ G.copy_mem)))) ((Jχ).map (sRχ).hom))).trans
      (congrArg (fun x => ((Tχ).map ((Jχ).map (sRχ).inv) ⊗ₘ (Tχ).map ((Jχ).map (sRχ).inv)) ≫ x ≫
          (Tχ).map ((Jχ).map (sRχ).hom))
        (Category.id_comp ((Tχ).map ((Jχ).map ((rIχ).map (Φ.rangeDagger.adjoint (strandCopy Φ G.copy_mem)))))))
  have sq : (toExtComponent χ).map (componentMulA P words Kc hG char G) =
      (Tχ).map ((Jχ).map ((rIχ).map (Φ.rangeDagger.adjoint (strandCopy Φ G.copy_mem)))) := by
    rw [toExtComponent_adjoint, toExtComponent_inComponent]
    exact congrArg (toComponent₂ χ).map (Extension.ι₂_map_adjoint (χ).ext _).symm
  exact ((h1.trans (congrArg (fun x => Functor.LaxMonoidal.μ pIχ
      ((stateComponentReading P words Kc hG char D₁).w αA)
      ((stateComponentReading P words Kc hG char D₁).w αA) ≫ (pIχ).map x) hT)).trans
    (μ_map_conj pIχ ((Tχ).map ((Jχ).map (sRχ).inv))
      ((Tχ).map ((Jχ).map ((rIχ).map (Φ.rangeDagger.adjoint (strandCopy Φ G.copy_mem)))))
      ((Tχ).map ((Jχ).map (sRχ).hom)))).trans
    (congrArg (fun x => (stateStrandIn P words Kc hG char ⊗ₘ stateStrandIn P words Kc hG char) ≫
      (Functor.LaxMonoidal.μ pIχ ((toExtComponent χ).obj ((toComponent χ).obj Kc.openedStrand))
          ((toExtComponent χ).obj ((toComponent χ).obj Kc.openedStrand)) ≫ (pIχ).map x) ≫
        stateStrandOut P words Kc hG char) sq.symm)

set_option maxHeartbeats 1600000 in
/-- **The unit of the strand in the palette with the extras** is the included unit of the strand in the unit
component, followed by the identification of the strand ranges. -/
theorem statePalette_unitReadA (G : Kc.OpenedGrades χ) :
    unitReadA P words (statePaletteReading P words Kc hG char D₁) =
      (Functor.LaxMonoidal.ε pIχ ≫ (pIχ).map ((toExtComponent χ).map (componentUnitA P words Kc hG char G))) ≫
        stateStrandOut P words Kc hG char := by
  have h1 : unitReadA P words (statePaletteReading P words Kc hG char D₁) =
      Functor.LaxMonoidal.ε pIχ ≫ (pIχ).map (unitReadA P words (stateComponentReading P words Kc hG char D₁)) := by
    unfold unitReadA
    rw [Functor.map_comp, ← Category.assoc]
    rfl
  have h2 : unitReadA P words (stateComponentReading P words Kc hG char D₁) =
      Functor.LaxMonoidal.ε Tχ ≫ (Tχ).map (unitReadA P words (Extension.readingToOpened₂ (χ).ext D₁ (χ).char Raχ)) := by
    unfold unitReadA
    rw [Functor.map_comp, ← Category.assoc]
    rfl
  have h3 : unitReadA P words (Extension.readingToOpened₂ (χ).ext D₁ (χ).char Raχ) =
      Functor.LaxMonoidal.ε Jχ ≫ (Jχ).map (unitReadA P words Raχ) :=
    (Category.assoc (Functor.LaxMonoidal.ε Jχ) ((Jχ).map (Raχ).e₀.inv)
      ((Jχ).map ((Raχ).G (stateUnitA P words)))).trans
      (congrArg (Functor.LaxMonoidal.ε Jχ ≫ ·) ((Jχ).map_comp (Raχ).e₀.inv ((Raχ).G (stateUnitA P words))).symm)
  have h4 : unitReadA P words Raχ = (rIχ).map (strandUnit Φ G.unit_mem) ≫ (sRχ).hom := by
    unfold unitReadA
    rw [stateAmbient_unitA P words G.unit_mem, Iso.inv_hom_id_assoc]
    exact Category.id_comp _
  have hJ : unitReadA P words (Extension.readingToOpened₂ (χ).ext D₁ (χ).char Raχ) =
      (Jχ).map ((rIχ).map (strandUnit Φ G.unit_mem)) ≫ (Jχ).map (sRχ).hom :=
    ((h3.trans (congrArg (fun x => Functor.LaxMonoidal.ε Jχ ≫ (Jχ).map x) h4)).trans
      ((congrArg (Functor.LaxMonoidal.ε Jχ ≫ ·)
        ((Jχ).map_comp ((rIχ).map (strandUnit Φ G.unit_mem)) (sRχ).hom)).trans
        (Category.assoc _ _ _).symm)).trans
      (congrArg (· ≫ (Jχ).map (sRχ).hom) (Category.id_comp ((Jχ).map ((rIχ).map (strandUnit Φ G.unit_mem)))))
  have hT : unitReadA P words (stateComponentReading P words Kc hG char D₁) =
      (Tχ).map ((Jχ).map ((rIχ).map (strandUnit Φ G.unit_mem))) ≫ (Tχ).map ((Jχ).map (sRχ).hom) :=
    ((h2.trans (congrArg (fun x => Functor.LaxMonoidal.ε Tχ ≫ (Tχ).map x) hJ)).trans
      ((congrArg (Functor.LaxMonoidal.ε Tχ ≫ ·)
        ((Tχ).map_comp ((Jχ).map ((rIχ).map (strandUnit Φ G.unit_mem))) ((Jχ).map (sRχ).hom))).trans
        (Category.assoc _ _ _).symm)).trans
      (congrArg (· ≫ (Tχ).map ((Jχ).map (sRχ).hom))
        (Category.id_comp ((Tχ).map ((Jχ).map ((rIχ).map (strandUnit Φ G.unit_mem))))))
  have sq : (toExtComponent χ).map (componentUnitA P words Kc hG char G) =
      (Tχ).map ((Jχ).map ((rIχ).map (strandUnit Φ G.unit_mem))) :=
    toExtComponent_inComponent _
  exact ((h1.trans (congrArg (fun x => Functor.LaxMonoidal.ε pIχ ≫ (pIχ).map x) hT)).trans
    ((congrArg (Functor.LaxMonoidal.ε pIχ ≫ ·)
      ((pIχ).map_comp ((Tχ).map ((Jχ).map ((rIχ).map (strandUnit Φ G.unit_mem))))
        ((Tχ).map ((Jχ).map (sRχ).hom)))).trans
      (Category.assoc _ _ _).symm)).trans
    (congrArg (fun x => (Functor.LaxMonoidal.ε pIχ ≫ (pIχ).map x) ≫ stateStrandOut P words Kc hG char) sq.symm)

section Grades

attribute [local instance] OpenedGrades.group OpenedGrades.fintype OpenedGrades.decEq

variable (G : Kc.OpenedGrades (stateDatum P words Kc hG char))

/-- **The product of the strand in a unit component is graded by the grade projectors** (naturality of the grade
projectors at the product and their tensor law). -/
theorem componentMulA_graded (a b : G.Γ) :
    ((G.grades.projection a).app ((toComponent χ).obj Kc.openedStrand) ⊗ₘ
        (G.grades.projection b).app ((toComponent χ).obj Kc.openedStrand)) ≫ componentMulA P words Kc hG char G ≫
      (G.grades.projection (a * b)).app ((toComponent χ).obj Kc.openedStrand) =
    ((G.grades.projection a).app ((toComponent χ).obj Kc.openedStrand) ⊗ₘ
        (G.grades.projection b).app ((toComponent χ).obj Kc.openedStrand)) ≫ componentMulA P words Kc hG char G :=
  G.grades.gradedMul_app _ a b

variable (hK : Kin.code = codePK P.atoms) [RigidCategory (UnitPalette (stateDatum P words Kc hG char))]
  [IsIdempotentComplete (UnitPalette (stateDatum P words Kc hG char))]

/-- The scaled pin of an opened point is the conjugate of the included grade projector of its grade. -/
theorem statePalette_pinA_incl (hr : Kin.reader = codeReader P.atoms) (hlabel : Function.Surjective G.label)
    (t : Fin (Fintype.card Kc.Point)) :
    (((Real.sqrt G.d : ℝ) : ℂ)) • statePinA P words (statePaletteReading P words Kc hG char D₁)
        (statePalettePoints P words Kc hG char D₁ hK) t =
      stateStrandIn P words Kc hG char ≫
        (pIχ).map ((toExtComponent χ).map ((G.grades.projection (tagGrade P words Kc hG char G hlabel t)).app
          ((toComponent χ).obj Kc.openedStrand))) ≫ stateStrandOut P words Kc hG char :=
  (statePalette_pinA_conj P words Kc hG char D₁ hK G hr hlabel t).trans
    (congrArg (fun x => stateStrandIn P words Kc hG char ≫ x ≫ stateStrandOut P words Kc hG char)
      (paletteInclusion_grade P words Kc hG char G _).symm)

set_option maxHeartbeats 3200000 in
/-- **The scaled pins of the grade reader of the strand grade its product** (Section 17), the indices multiplying
as the grades of the points: the scaled pins and the product of the strand are the conjugates of the included grade
projectors and the included product of the unit component, where the grade projectors grade the product. -/
theorem statePalette_gradedMulR (hr : Kin.reader = codeReader P.atoms) (hlabel : Function.Surjective G.label) :
    GradedMulR P words (statePaletteReading P words Kc hG char D₁)
      (fun t => (((Real.sqrt G.d : ℝ) : ℂ)) • statePinA P words (statePaletteReading P words Kc hG char D₁)
        (statePalettePoints P words Kc hG char D₁ hK) t)
      (gradeIdxMul (tagGrade_bijective P words Kc hG char G hlabel)) := by
  have hC : ∀ a b, ((G.grades.projection (tagGrade P words Kc hG char G hlabel a)).app
        ((toComponent χ).obj Kc.openedStrand) ⊗ₘ
      (G.grades.projection (tagGrade P words Kc hG char G hlabel b)).app ((toComponent χ).obj Kc.openedStrand)) ≫
      componentMulA P words Kc hG char G ≫
      (G.grades.projection (tagGrade P words Kc hG char G hlabel
        (gradeIdxMul (tagGrade_bijective P words Kc hG char G hlabel) a b))).app ((toComponent χ).obj Kc.openedStrand) =
    ((G.grades.projection (tagGrade P words Kc hG char G hlabel a)).app ((toComponent χ).obj Kc.openedStrand) ⊗ₘ
      (G.grades.projection (tagGrade P words Kc hG char G hlabel b)).app ((toComponent χ).obj Kc.openedStrand)) ≫
      componentMulA P words Kc hG char G := fun a b => by
    rw [gradeIdxMul_apply (tagGrade_bijective P words Kc hG char G hlabel)]
    exact componentMulA_graded P words Kc hG char G _ _
  have hE := gradedMul_map_of (toExtComponent χ) (componentMulA P words Kc hG char G)
    ((toExtComponent χ).map (componentMulA P words Kc hG char G) :
      (toExtComponent χ).obj ((toComponent χ).obj Kc.openedStrand) ⊗
          (toExtComponent χ).obj ((toComponent χ).obj Kc.openedStrand) ⟶
        (toExtComponent χ).obj ((toComponent χ).obj Kc.openedStrand))
    ((Category.id_comp _).symm : (toExtComponent χ).map (componentMulA P words Kc hG char G) =
      Functor.LaxMonoidal.μ (toExtComponent χ) ((toComponent χ).obj Kc.openedStrand)
        ((toComponent χ).obj Kc.openedStrand) ≫ (toExtComponent χ).map (componentMulA P words Kc hG char G))
    (fun t => (G.grades.projection (tagGrade P words Kc hG char G hlabel t)).app ((toComponent χ).obj Kc.openedStrand))
    (gradeIdxMul (tagGrade_bijective P words Kc hG char G hlabel)) hC
  have hPI := gradedMul_map_of pIχ
    ((toExtComponent χ).map (componentMulA P words Kc hG char G) :
      (toExtComponent χ).obj ((toComponent χ).obj Kc.openedStrand) ⊗
          (toExtComponent χ).obj ((toComponent χ).obj Kc.openedStrand) ⟶
        (toExtComponent χ).obj ((toComponent χ).obj Kc.openedStrand))
    (Functor.LaxMonoidal.μ pIχ ((toExtComponent χ).obj ((toComponent χ).obj Kc.openedStrand))
        ((toExtComponent χ).obj ((toComponent χ).obj Kc.openedStrand)) ≫
      (pIχ).map ((toExtComponent χ).map (componentMulA P words Kc hG char G))) rfl
    (fun t => (toExtComponent χ).map ((G.grades.projection (tagGrade P words Kc hG char G hlabel t)).app
      ((toComponent χ).obj Kc.openedStrand)))
    (gradeIdxMul (tagGrade_bijective P words Kc hG char G hlabel)) hE
  intro a b
  have hconj := gradedMul_conj (stateStrandIn P words Kc hG char) (stateStrandOut P words Kc hG char)
    (stateStrandOut_comp_in P words Kc hG char)
    (Functor.LaxMonoidal.μ pIχ ((toExtComponent χ).obj ((toComponent χ).obj Kc.openedStrand))
        ((toExtComponent χ).obj ((toComponent χ).obj Kc.openedStrand)) ≫
      (pIχ).map ((toExtComponent χ).map (componentMulA P words Kc hG char G)))
    (fun t => (pIχ).map ((toExtComponent χ).map ((G.grades.projection (tagGrade P words Kc hG char G hlabel t)).app
      ((toComponent χ).obj Kc.openedStrand)))) a b (gradeIdxMul (tagGrade_bijective P words Kc hG char G hlabel) a b)
    (hPI a b)
  try dsimp only
  rw [statePalette_pinA_incl P words Kc hG char D₁ G hK hr hlabel a,
    statePalette_pinA_incl P words Kc hG char D₁ G hK hr hlabel b,
    statePalette_pinA_incl P words Kc hG char D₁ G hK hr hlabel
      (gradeIdxMul (tagGrade_bijective P words Kc hG char G hlabel) a b),
    statePalette_mulReadA P words Kc hG char D₁ G]
  exact hconj

/-- **The unit of the strand is fixed by the scaled pin of the neutral point** (Theorem 13.16, `P̂_0 η = η`). -/
theorem statePalette_unitNeutral (hr : Kin.reader = codeReader P.atoms) (hlabel : Function.Surjective G.label) :
    unitReadA P words (statePaletteReading P words Kc hG char D₁) ≫
        ((((Real.sqrt G.d : ℝ) : ℂ)) • statePinA P words (statePaletteReading P words Kc hG char D₁)
          (statePalettePoints P words Kc hG char D₁ hK)
          (gradeIdxOne (tagGrade_bijective P words Kc hG char G hlabel))) =
      unitReadA P words (statePaletteReading P words Kc hG char D₁) := by
  have hfix : (Functor.LaxMonoidal.ε pIχ ≫ (pIχ).map ((toExtComponent χ).map (componentUnitA P words Kc hG char G))) ≫
      (pIχ).map ((toExtComponent χ).map ((G.grades.projection 1).app ((toComponent χ).obj Kc.openedStrand))) =
      Functor.LaxMonoidal.ε pIχ ≫ (pIχ).map ((toExtComponent χ).map (componentUnitA P words Kc hG char G)) :=
    (Category.assoc _ _ _).trans (congrArg (Functor.LaxMonoidal.ε pIχ ≫ ·)
      (((pIχ).map_comp _ _).symm.trans (congrArg (pIχ).map
        (((toExtComponent χ).map_comp _ _).symm.trans (congrArg (toExtComponent χ).map G.unit_grade)))))
  rw [statePalette_pinA_incl P words Kc hG char D₁ G hK hr hlabel,
    gradeIdxOne_apply (tagGrade_bijective P words Kc hG char G hlabel), statePalette_unitReadA P words Kc hG char D₁ G]
  exact comp_conj_of_comp_eq (stateStrandIn P words Kc hG char) (stateStrandOut P words Kc hG char)
    (stateStrandOut_comp_in P words Kc hG char) _ _ hfix

section Link

attribute [local instance] readingCutOpenedMonoidal readingCutOpenedPreadditive readingCutOpenedLinear
  readingCutInclusion
attribute [local instance] readingCutCompletedMonoidal readingCutCompletedPreadditive readingCutCompletedLinear
  readingCutToCompleted readingCutNKaroubiLinear readingCutNKaroubiMonoidal readingCutNKaroubiPreadditive
  readingCutNKaroubiMonoidalLinear readingCutProjectionMonoidal readingCutProjectionIncl
  readingCutDCProjectionMonoidal readingCutProjectionContractive readingCutProjectionCompleted
  readingCutProjectionCompletedPreadditive readingCutProjectionCompletedLinear readingCutProjectionToCompleted
attribute [local instance] readingCutResolves readingCutCongruence readingCutQuotientMonoidal
  readingCutQuotientProjection readingCutQuotientPreadditive readingCutQuotientLinear readingCutKaroubiMonoidal
  readingCutKaroubiLinear readingCutKaroubiPreadditive readingCutKaroubiMonoidalLinear
  readingCutCutProjectionMonoidal readingCutCutIncl paletteOrbitCutMonoidal
attribute [local instance] paletteOrbitCut_additive paletteOrbitCut_linear

variable {T' : G.paletteGrades.toStructuralGrading.Balanced}
  {monodromy : ∀ X Y : UnitPalette (stateDatum P words Kc hG char), (β_ X Y).hom ≫ (β_ Y X).hom =
    ∑ a, ∑ b, T'.phase a b • ((G.paletteGrades.projection a).app X ⊗ₘ (G.paletteGrades.projection b).app Y)}
  (Ssym : SymmetryInput G.paletteGrades T' monodromy)

attribute [local instance] gradeSplitInst1 gradeSplitInst2 gradeSplitInst3 gradeSplitInst4 gradeSplitInst5
  gradeSplitInst6 gradeSplitInst7 gradeSplitInst8 gradeSplitInst9 gradeSplitInst10 gradeSplitInst11

variable {J' : G.paletteGrades.Even T' ⥤ Center (UnitPalette₂ (stateDatum P words Kc hG char))} [J'.Braided]
  {dE : MonoidalDagger (G.paletteGrades.Even T')}
  (Kf : DaggerFibre dE (paletteDagger₂ (stateDatum P words Kc hG char)) (centralImage J') Ssym.fib)
  (passageUnitary : ∀ (X : G.paletteGrades.Even T') (Y : UnitPalette₂ (stateDatum P words Kc hG char)),
    (paletteDagger₂ (stateDatum P words Kc hG char)).adjoint (centralPassage J' X Y).hom =
      (centralPassage J' X Y).inv)
  (τ : centralImage J' ≅ centralImage (G.paletteGrades.evenCenter T') ⋙
    paletteInclusion (stateDatum P words Kc hG char)) [NatTrans.IsMonoidal τ.hom]
  (N : CStarNorm (daggerMonoidalOpened Kf passageUnitary).toComplexDagger) [hN : N.TensorContractive]
  (S : CompletedOrbitSelection (completedProjectionNorm N)
    (InvertibleLabel (Karoubi (Opened (centralImage (G.paletteGrades.evenCenter T')) Ssym.fib))))

end Link

end Grades

end PaletteChain

end SymPlGH.Evaluation.Ordinary.Palette
