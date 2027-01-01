module

public import SymPlGH.Evaluation.Ordinary.Palette.StatePaletteFusion

/-!
# The group law of the code at the opened points of the palette with the extras and of the cut

The group-law tensor `add : K_D ⊗ K_D → K_D`, `e_a ⊗ e_b ↦ e_(a+b)`, has the entries `[a + b = c]` in the
opening (Lemmas 17.15 and 17.16).

The scaled pins of the grade reader of the strand are self-adjoint idempotents (`statePalette_pinA_idem`,
`statePalette_pinA_adj`) and a scaled coisometry for the product of the strand (`statePalette_coisometryR`). So the
group law of the code sends `p_g ⊗ p_h` to `(√d |Γ|)⁻¹ p_(g+h)` at the opened points of the palette with the extras,
the indices multiplying as the grades of the points (`statePalette_addPassLiteral`), when the opened points pass the
code passage past the strand literally. A product of two points equal to a multiple of a point stays one along a
monoidal functor (`products_map`), so the group law passes to the opened points of the pointed cut category of a
selected orbit (`stateCutPoints_add`).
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
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open scoped Matrix Kronecker

/-! ## Products of points along a monoidal functor -/

section Products

universe u₁ v₁ u₂ v₂

variable {Q₁ : Type u₁} [Category.{v₁} Q₁] [Preadditive Q₁] [Linear ℂ Q₁] [MonoidalCategory Q₁]
  [MonoidalPreadditive Q₁] [MonoidalLinear ℂ Q₁]
  {Q₂ : Type u₂} [Category.{v₂} Q₂] [Preadditive Q₂] [Linear ℂ Q₂] [MonoidalCategory Q₂]
  [MonoidalPreadditive Q₂] [MonoidalLinear ℂ Q₂] (Ψ : Q₁ ⥤ Q₂) [Ψ.Monoidal] [Ψ.Linear ℂ]

/-- **A product of two points equal to a multiple of a point stays one along a monoidal functor**, the points read
through the unit comparison and the product through the tensor comparison. -/
theorem products_map {K' : Q₁} (p p' r : 𝟙_ Q₁ ⟶ K') (m : K' ⊗ K' ⟶ K') (c : ℂ)
    (h : (λ_ (𝟙_ Q₁)).inv ≫ (p ⊗ₘ p') ≫ m = c • r) :
    (λ_ (𝟙_ Q₂)).inv ≫ (((Functor.Monoidal.εIso Ψ).hom ≫ Ψ.map p) ⊗ₘ ((Functor.Monoidal.εIso Ψ).hom ≫ Ψ.map p')) ≫
      ((Functor.Monoidal.μIso Ψ K' K').hom ≫ Ψ.map m) = c • ((Functor.Monoidal.εIso Ψ).hom ≫ Ψ.map r) := by
  simp only [Functor.Monoidal.εIso_hom, Functor.Monoidal.μIso_hom]
  rw [← tensorHom_comp_tensorHom_assoc, Functor.LaxMonoidal.μ_natural_assoc,
    tensorHom_def' (Functor.LaxMonoidal.ε Ψ) (Functor.LaxMonoidal.ε Ψ)]
  have hu : (λ_ (𝟙_ Q₂)).inv ≫ (𝟙_ Q₂ ◁ Functor.LaxMonoidal.ε Ψ) ≫ (Functor.LaxMonoidal.ε Ψ ▷ Ψ.obj (𝟙_ Q₁)) ≫
      Functor.LaxMonoidal.μ Ψ (𝟙_ Q₁) (𝟙_ Q₁) = Functor.LaxMonoidal.ε Ψ ≫ Ψ.map (λ_ (𝟙_ Q₁)).inv := by
    rw [Functor.Monoidal.map_leftUnitor_inv, leftUnitor_inv_naturality_assoc]
  simp only [Category.assoc]
  rw [reassoc_of% hu, ← Ψ.map_comp_assoc, ← Ψ.map_comp, Category.assoc, h, Functor.map_smul, Linear.comp_smul]

end Products

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))

/-! ## The group law along a reading followed by a dagger tensor functor -/

section Comp

universe u v u' v'

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q]
  {Q' : Type u'} [Category.{v'} Q'] [Preadditive Q'] [Linear ℂ Q'] [MonoidalCategory Q']
  [MonoidalPreadditive Q'] [MonoidalLinear ℂ Q']
  {d : MonoidalDagger Q} {d' : MonoidalDagger Q'} (R : GeneratedReading d (statePalette P words))
  (Φ : Q ⥤ Q') [Φ.Monoidal] [Φ.Additive] [Φ.Linear ℂ]
  (map_adjoint : ∀ {X Y : Q} (f : X ⟶ Y), Φ.map (d.adjoint f) = d'.adjoint (Φ.map f))
  (μ_unitary : ∀ X Y : Q, d'.adjoint (Functor.Monoidal.μIso Φ X Y).hom = (Functor.Monoidal.μIso Φ X Y).inv)
  (ε_unitary : d'.adjoint (Functor.Monoidal.εIso Φ).hom = (Functor.Monoidal.εIso Φ).inv)
  (faithful : ∀ {X Y : Word (PLetter L.period)} (f : (statePalette P words).homSpan X Y),
    Φ.map (R.G f) = 0 → R.G f = 0)

/-- **The group law at the opened points stays one along a reading followed by a functor**, the points read through
the unit comparison. -/
theorem add_comp {D : ℕ} (O : OpenedPoints d (R.w (.letter none)) D) {c : ℂ} {add : Fin D → Fin D → Fin D}
    (h : AddPassLiteral P words R O c add) (g k : Fin D) :
    (λ_ (𝟙_ Q')).inv ≫ (((Functor.Monoidal.εIso Φ).hom ≫ Φ.map (O.pt g)) ⊗ₘ
        ((Functor.Monoidal.εIso Φ).hom ≫ Φ.map (O.pt k))) ≫
      addR P words (R.comp Φ map_adjoint μ_unitary ε_unitary faithful) =
      c • ((Functor.Monoidal.εIso Φ).hom ≫ Φ.map (O.pt (add g k))) := by
  have e := products_map Φ (O.pt g) (O.pt k) (O.pt (add g k)) (addR P words R) c (h g k)
  change _ ≫ _ ≫ (((Functor.Monoidal.μIso Φ _ _).hom ≫ Φ.map (R.e (.letter none) (.letter none)).inv) ≫
    Φ.map (R.G (stateGenH P words (statePaletteGen P words .kAdd)))) = _
  rw [Category.assoc, ← Φ.map_comp]
  exact e

end Comp

/-! ## The group law at the opened points of the palette with the extras -/

section PaletteGroupLaw

variable {Φ : TypedFamily (liftAlph L P.hdiag P.frt)} {Kin : Structural.CodeOpeningInput Φ.passage}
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
attribute [local instance] OpenedGrades.group OpenedGrades.fintype OpenedGrades.decEq
attribute [local instance] to_ext_component_additive to_ext_component_linear

set_option quotPrecheck false in
local notation "Rχ" => statePaletteReading P words Kc hG char D₁

variable (G : Kc.OpenedGrades (stateDatum P words Kc hG char)) (hK : Kin.code = codePK P.atoms)
  [RigidCategory (UnitPalette (stateDatum P words Kc hG char))]
  [IsIdempotentComplete (UnitPalette (stateDatum P words Kc hG char))]

set_option maxHeartbeats 550000 in
/-- **The group law of the code at the opened points of the palette with the extras** (Lemma 17.15): the group
law sends `p_g ⊗ p_h` to `(√d |Γ|)⁻¹ p_(g+h)`, the indices multiplying as the grades of the points, when the
opened points pass the code passage past the strand literally. -/
theorem statePalette_addPassLiteral (hr : Kin.reader = codeReader P.atoms) (hlabel : Function.Surjective G.label)
    (hpass : PassLiteral P words (Rχ) (statePalettePoints P words Kc hG char D₁ hK) αA
      (stateCodePassage P words αA)) :
    AddPassLiteral P words (Rχ) (statePalettePoints P words Kc hG char D₁ hK)
      ((((Real.sqrt G.d : ℝ) : ℂ) * (Fintype.card G.Γ : ℂ))⁻¹)
      (gradeIdxMul (tagGrade_bijective P words Kc hG char G hlabel)) :=
  addPassLiteral_of_hadamard P words (Rχ) (statePalettePoints P words Kc hG char D₁ hK) hpass
    (sqrt_gradeD_ne_zero P words Kc hG char G) (by rw [Complex.star_def, Complex.conj_ofReal])
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (statePalette_pinA_idem P words Kc hG char D₁ hK G hr hlabel)
    (statePalette_pinA_adj P words Kc hG char D₁ hK G hr hlabel)
    (statePalette_coisometryR P words Kc hG char D₁ G hK hr hlabel)

end PaletteGroupLaw

/-! ## The group law at the opened points of the pointed cut category -/

section Cut

variable {C : Type} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {paletteDagger : MonoidalDagger C}
variable {E : Type} [Category.{0} E] [MonoidalCategory E] [BraidedCategory E] [Preadditive E] [Linear ℂ E]
  [RightRigidCategory E] {dE : MonoidalDagger E}
  {J' : E ⥤ Center C} [J'.Braided] {F : E ⥤ ModuleCat.{0} ℂ} [F.LaxBraided]
  (Kf : DaggerFibre dE paletteDagger (centralImage J') F)
  (passageUnitary : ∀ (X : E) (Y : C), paletteDagger.adjoint (centralPassage J' X Y).hom =
    (centralPassage J' X Y).inv)

attribute [local instance] readingCutOpenedMonoidal readingCutOpenedPreadditive readingCutOpenedLinear
  readingCutInclusion

variable (N : CStarNorm (daggerMonoidalOpened Kf passageUnitary).toComplexDagger) [T : N.TensorContractive]

attribute [local instance] readingCutCompletedMonoidal readingCutCompletedPreadditive readingCutCompletedLinear
  readingCutToCompleted readingCutNKaroubiLinear readingCutNKaroubiMonoidal readingCutNKaroubiPreadditive
  readingCutNKaroubiMonoidalLinear readingCutProjectionMonoidal readingCutProjectionIncl
  readingCutDCProjectionMonoidal readingCutProjectionContractive readingCutProjectionCompleted
  readingCutProjectionCompletedPreadditive readingCutProjectionCompletedLinear readingCutProjectionToCompleted

variable {Ab : Type} [Group Ab] (S : CompletedOrbitSelection (completedProjectionNorm N) Ab)

attribute [local instance] readingCutResolves readingCutCongruence readingCutQuotientMonoidal
  readingCutQuotientProjection readingCutQuotientPreadditive readingCutQuotientLinear readingCutKaroubiMonoidal
  readingCutKaroubiLinear readingCutKaroubiPreadditive readingCutKaroubiMonoidalLinear
  readingCutCutProjectionMonoidal readingCutCutIncl paletteOrbitCutMonoidal
attribute [local instance] paletteOrbitCut_additive paletteOrbitCut_linear

variable (R : GeneratedReading paletteDagger (statePalette P words)) (hR : R.UnitDetects)
  {D : ℕ} (O : OpenedPoints paletteDagger (R.w (.letter none)) D)

/-- **The group law of the code at the opened points of the pointed cut category**, when it holds at the opened
points of the palette. -/
theorem stateCutPoints_add {c : ℂ} {add : Fin D → Fin D → Fin D} (h : AddPassLiteral P words R O c add) :
    AddPassLiteral P words (stateCutReading P words Kf passageUnitary N S R hR)
      (stateCutPoints P words Kf passageUnitary N S R hR O) c add := by
  unfold AddPassLiteral stateCutReading stateCutPoints
  intro g k
  exact add_comp P words R (paletteOrbitCut Kf passageUnitary N S)
    (paletteOrbitCut_daggerTensor Kf passageUnitary N S).map_adjoint
    (paletteOrbitCut_daggerTensor Kf passageUnitary N S).μ_unitary
    (paletteOrbitCut_daggerTensor Kf passageUnitary N S).ε_unitary
    (fun f h => GeneratedReading.faithful_of_unitDetects hR _ (orbitCut_unit_ne_zero S) f h) O h g k

end Cut

end SymPlGH.Evaluation.Ordinary.Palette
