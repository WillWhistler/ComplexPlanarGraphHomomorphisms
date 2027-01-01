module

public import SymPlGH.Evaluation.Ordinary.Palette.CupTransport
public import SymPlGH.Evaluation.Ordinary.Palette.CutLoopWeights
public import SymPlGH.Evaluation.Ordinary.Palette.StateOrbitCut
public import SymPlGH.Evaluation.Symmetric.OrbitCutShift

/-!
# Standard cups carried to the pointed cut category

Lemma 17.16 (the functor to the pointed cut category is a dagger tensor functor; the regular fibre over the roster).

Let a palette with a monoidal dagger be opened along a central functor with a dagger fibre and unitary passages,
completed in a tensor-contractive C⋆ norm, and let `S` be a selected orbit of the completion of its projections. The
functor to the pointed cut category factors through the projections of the completed opening; the rest of it, the
completion of the projections, the orbit quotient and its projections, is a dagger tensor functor (`cutTail`,
`cutTail_daggerTensor`), additive and linear. A projection object whose completion is isomorphic to a label of the
orbit covers every roster label unitarily (`cut_cover`), by the closure of the labels of the orbit under the roster
labels and the positivity of the labels at the cut. The read cup of a reading at the cut is the image of its read cup
in the palette (`paletteCut_readCup`, `paletteCut_cup`). So a dagger tensor functor into the projections of the
completed opening carrying a cup with a standard decomposition over unitary labels, whose labels complete to labels of
the orbit, to the read cup of a word, makes every read cup at the cut identified with it by a unitary standard in the
regular fibre over the roster (`cutCup_standard_of`), for a second reading whose cup is identified with it by unitaries
(`CupIdentified`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.CompactOpening.GradeProjectors SymPlGH.Evaluation.Symmetric
open SymPlGH.NeutralReconstruction SymPlGH.ComplexDagger SymPlGH.Decision.Spaces
open Functor.LaxMonoidal (ε μ)
open Functor.OplaxMonoidal (η δ)
open scoped Matrix

section Tail

variable {P' : Type} [Category.{0} P'] [Preadditive P'] [Linear ℂ P'] [MonoidalCategory P']
  [MonoidalPreadditive P'] [MonoidalLinear ℂ P'] {paletteDagger : MonoidalDagger P'}
  {E : Type} [Category.{0} E] [MonoidalCategory E] [BraidedCategory E] [Preadditive E] [Linear ℂ E]
  [RightRigidCategory E] {dE' : MonoidalDagger E}
  {JE : E ⥤ Center P'} [JE.Braided] {FE : E ⥤ ModuleCat.{0} ℂ} [FE.LaxBraided]
  (K : DaggerFibre dE' paletteDagger (centralImage JE) FE)
  (pU : ∀ (X : E) (Y : P'), paletteDagger.adjoint (centralPassage JE X Y).hom = (centralPassage JE X Y).inv)

attribute [local instance] readingCutOpenedMonoidal readingCutOpenedPreadditive readingCutOpenedLinear
  readingCutInclusion

variable (N : CStarNorm (daggerMonoidalOpened K pU).toComplexDagger) [hN : N.TensorContractive]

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

local notation "DCt" => CStarNorm.monoidalDaggerCompleted (daggerMonoidalOpened K pU) N hN
local notation "Mt" => completedProjectionNorm N
local notation "Jt" => completedOrbitIdeal (Mt) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "qt" => CategoryTheory.Quotient.functor (closedOrbitRel (Jt))
local notation "Dqt" => completedOrbitMonoidalDagger (Mt) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "OCt" => OrbitCut (Mt) S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
  S.labels.tensorIso S.point
local notation "dCt" => orbitCutDagger (Mt) S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
  S.labels.tensorIso S.point

/-- **The tail of the functor to the pointed cut category**: the completion of the projections, the orbit quotient and
its projections. -/
def cutTail : DaggerKaroubi (DCt).toComplexDagger ⥤ OCt := (Mt).toCompleted ⋙ (qt) ⋙ projectionIncl (Dqt)

/-- The tail of the functor to the pointed cut category is strong monoidal, with the composite comparisons. -/
@[instance_reducible]
def cutTailMonoidal : (cutTail K pU N S).Monoidal :=
  monoidalCompOf _ _ ((Mt).monoidalToCompleted (readingCutProjectionContractive K pU N))
    (monoidalCompOf _ _ (completedOrbitProjectionMonoidal (Mt) S.dagger S.dagger_eq S.labels.obj
      S.labels.inverse S.labels.unitIso S.labels.tensorIso S.point) (projectionInclMonoidal (Dqt)))

attribute [local instance] cutTailMonoidal

/-- **The tail of the functor to the pointed cut category is a dagger tensor functor** (Lemma 17.16). -/
theorem cutTail_daggerTensor : DaggerTensorFunctor (DaggerKaroubi.monoidalDagger (DCt)) (dCt) (cutTail K pU N S) := by
  let mq := completedOrbitProjectionMonoidal (Mt) S.dagger S.dagger_eq S.labels.obj
    S.labels.inverse S.labels.unitIso S.labels.tensorIso S.point
  let m₆ := projectionInclMonoidal (Dqt)
  let m₄ := projectionToCompletedMonoidal K pU N
  have h₆ := projectionIncl_daggerTensor (Dqt)
  have h₅ := daggerTensor_comp_of (hΦ := mq) (hΨ := m₆) (orbitProjection_daggerTensor S) h₆
  have h₄' := daggerTensor_of (d₁ := DaggerKaroubi.monoidalDagger (DCt)) (d₂ := S.dagger)
    (Φ := (Mt).toCompleted) m₄ (fun {X Y} f => by
      have e : ∀ g : ((Mt).toCompleted.obj X ⟶ (Mt).toCompleted.obj Y),
          S.dagger.adjoint g = (Mt).dagger.adjoint g := fun g => by rw [S.dagger_eq]
      rw [e]
      exact (CStarNorm.completedAdjoint_embed _ f).symm)
    (fun _ _ => S.dagger.adjoint_id _) (S.dagger.adjoint_id _)
  exact daggerTensor_comp_of h₄' h₅

/-- The tail of the functor to the pointed cut category is additive. -/
theorem cutTail_additive : (cutTail K pU N S).Additive := by
  have h₄ : (Mt).toCompleted.Additive := inferInstance
  have h₅ : (qt).Additive := inferInstance
  have h₆ : (projectionIncl (Dqt)).Additive := inferInstance
  exact additive_comp_of _ _ h₄ (additive_comp_of _ _ h₅ h₆)

/-- The tail of the functor to the pointed cut category is `ℂ`-linear. -/
theorem cutTail_linear : (cutTail K pU N S).Linear ℂ := by
  have h₄ : (Mt).toCompleted.Linear ℂ := inferInstance
  have h₅ : (qt).Linear ℂ := inferInstance
  have h₆ : (projectionIncl (Dqt)).Linear ℂ := inferInstance
  exact linear_comp_of _ _ h₄ (linear_comp_of _ _ h₅ h₆)

attribute [local instance] cutTail_additive cutTail_linear

variable (squares : ∀ {W X : (completedProjectionNorm N).Completed} (f : W ⟶ X),
  ∃ g : W ⟶ W, f ≫ (completedProjectionNorm N).dagger.adjoint f = g ≫ (completedProjectionNorm N).dagger.adjoint g)

/-- **The image of a projection object isomorphic to a label of the orbit covers every roster label unitarily**: if
its completion is isomorphic to the label `a`, then its image in the pointed cut category tensored with a roster label
`l` is unitarily isomorphic to a roster label. -/
theorem cut_cover (Y : DaggerKaroubi (DCt).toComplexDagger) (a : Ab)
    (hY : Nonempty ((Mt).toCompleted.obj Y ≅ S.labels.obj a)) (l : OrbitRoster S) :
    ∃ (r : OrbitRoster S) (v : (orbitRosterPointed S squares).obj r ⟶
        (cutTail K pU N S).obj Y ⊗ (orbitRosterPointed S squares).obj l),
      (dCt).adjoint v ≫ v = 𝟙 _ := by
  let := S.finiteLabels
  let := completedUnitAction (Mt) S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
    S.labels.tensorIso
  have i := Classical.choice hY
  have j : (cutTail K pU N S).obj Y ≅ orbitLabelCut S a :=
    ((qt) ⋙ projectionIncl (Dqt)).mapIso i
  have hc := orbitLabelCut_close S squares a l
  have k := Classical.choice hc.choose_spec
  have hv := PositiveLabels.exists_unitary_of_iso (orbitPositiveLabels (Mt) S.dagger S.dagger_eq S.labels.obj
    S.labels.inverse S.labels.unitIso S.labels.tensorIso S.point squares) (whiskerRightIso j _ ≪≫ k)
  exact ⟨hc.choose, hv.choose, hv.choose_spec.2⟩

/-- **The read cup of a reading of the palette at the pointed cut category** is the image of its read cup in the
palette, through the comparisons of the functor to the cut. -/
theorem paletteCut_readCup {L : Type} {F : Alphabet L} (R : GeneratedReading paletteDagger F) (hR : R.UnitDetects)
    {A : Word L} (ωR : F.homSpan .empty (.tensor A A)) :
    readCup (R.comp (paletteOrbitCut K pU N S)
      (paletteOrbitCut_daggerTensor K pU N S).map_adjoint (paletteOrbitCut_daggerTensor K pU N S).μ_unitary
      (paletteOrbitCut_daggerTensor K pU N S).ε_unitary
      (fun f h => GeneratedReading.faithful_of_unitDetects hR _ (orbitCut_unit_ne_zero S) f h)) ωR =
      ε (paletteOrbitCut K pU N S) ≫ (paletteOrbitCut K pU N S).map (readCup R ωR) ≫
        δ (paletteOrbitCut K pU N S) (R.w A) (R.w A) :=
  readCup_comp R (paletteOrbitCut K pU N S) _ _ _ _ ωR

/-- **A cup through the functor to the pointed cut category** is the cup through the projections of the completed
opening, carried by the tail. -/
theorem paletteCut_cup {X Y : P'} (x : 𝟙_ P' ⟶ X ⊗ Y) :
    ε (paletteOrbitCut K pU N S) ≫ (paletteOrbitCut K pU N S).map x ≫ δ (paletteOrbitCut K pU N S) X Y =
      ε (cutTail K pU N S) ≫ (cutTail K pU N S).map (ε (projectionIncl (DCt)) ≫ (projectionIncl (DCt)).map
        (ε N.toCompleted ≫ N.toCompleted.map (ε (inclusion (centralImage JE) FE) ≫
          (inclusion (centralImage JE) FE).map x ≫ δ (inclusion (centralImage JE) FE) X Y) ≫ δ N.toCompleted _ _) ≫
        δ (projectionIncl (DCt)) _ _) ≫ δ (cutTail K pU N S) _ _ :=
  cup_map_comp₄ (inclusion (centralImage JE) FE) N.toCompleted (projectionIncl (DCt)) (cutTail K pU N S) x

/-- **A standard decomposition over the projections of the completed opening gives a standard read cup at the pointed
cut category** (Lemma 17.16): let a dagger tensor functor `Ψ₀` into the projections of the
completed palette opening carry a cup `ω₁` with a standard decomposition over unitary labels whose completions are
labels of the orbit, and let a unitary `e₀` identify the image of `ω₁` with the read cup of a word `A` of a reading of
the palette whose nonzero read maps generate the unit. Then the read cup of `A` at the pointed cut category is
standard in the regular fibre over the roster: the tail to the cut carries the decomposition, the labels cover the
roster labels unitarily, and the read cup at the cut is the image of the read cup in the palette. -/
theorem cutCup_standard_of {Q₁ : Type*} [Category Q₁] [Preadditive Q₁] [Linear ℂ Q₁] [MonoidalCategory Q₁]
    [MonoidalPreadditive Q₁] [MonoidalLinear ℂ Q₁] {d₁ : MonoidalDagger Q₁}
    (Ψ₀ : Q₁ ⥤ DaggerKaroubi (DCt).toComplexDagger) [Ψ₀.Monoidal] [Ψ₀.Additive] [Ψ₀.Linear ℂ]
    (hΨ₀ : DaggerTensorFunctor d₁ (DaggerKaroubi.monoidalDagger (DCt)) Ψ₀)
    {Λ : Type*} [Group Λ] [Fintype Λ] (Ls : UnitaryLabels d₁ Λ) (lab : Λ → Ab)
    (hlab : ∀ b, Nonempty ((Mt).toCompleted.obj (Ψ₀.obj (Ls.obj b)) ≅ S.labels.obj (lab b)))
    {V₁ : Q₁} (ω₁ : 𝟙_ Q₁ ⟶ V₁ ⊗ V₁)
    (hdec : ∃ (n : Λ → ℕ) (u : ∀ a, Fin (n a) → (Ls.obj a ⟶ V₁)),
      (∀ a i j, u a i ≫ d₁.adjoint (u a j) = if i = j then 𝟙 _ else 0) ∧
      (∑ a, ∑ i, d₁.adjoint (u a i) ≫ u a i = 𝟙 V₁) ∧
      (∀ a, Ls.cupMat u ω₁ a * (Ls.cupMat u ω₁ a)ᴴ = 1) ∧
      (∀ a, (Ls.cupMat u ω₁ a)ᴴ * Ls.cupMat u ω₁ a = 1) ∧
      ω₁ = ∑ a, ∑ i, ∑ k, Ls.cupMat u ω₁ a i k • (Ls.cup a ≫ (u a i ⊗ₘ u a⁻¹ k)))
    {L : Type} {F : Alphabet L} (R : GeneratedReading paletteDagger F) (hR : R.UnitDetects) {A : Word L}
    (ωR : F.homSpan .empty (.tensor A A))
    (e₀ : Ψ₀.obj V₁ ⟶ (projectionIncl (DCt)).obj (N.toCompleted.obj ((inclusion (centralImage JE) FE).obj (R.w A))))
    (he₀ : e₀ ≫ (DaggerKaroubi.monoidalDagger (DCt)).adjoint e₀ = 𝟙 _)
    (he₀' : (DaggerKaroubi.monoidalDagger (DCt)).adjoint e₀ ≫ e₀ = 𝟙 _)
    (hcup₀ : (ε Ψ₀ ≫ Ψ₀.map ω₁ ≫ δ Ψ₀ V₁ V₁) ≫ (e₀ ⊗ₘ e₀) =
      ε (projectionIncl (DCt)) ≫ (projectionIncl (DCt)).map (ε N.toCompleted ≫
        N.toCompleted.map (ε (inclusion (centralImage JE) FE) ≫ (inclusion (centralImage JE) FE).map (readCup R ωR) ≫
          δ (inclusion (centralImage JE) FE) (R.w A) (R.w A)) ≫ δ N.toCompleted _ _) ≫
        δ (projectionIncl (DCt)) _ _)
    {L₂ : Type} {F₂ : Alphabet L₂} (R₂ : GeneratedReading (dCt) F₂) {A₂ : Word L₂}
    (ω₂ : F₂.homSpan .empty (.tensor A₂ A₂))
    (w : R₂.w A₂ ⟶ (R.comp (paletteOrbitCut K pU N S)
      (paletteOrbitCut_daggerTensor K pU N S).map_adjoint (paletteOrbitCut_daggerTensor K pU N S).μ_unitary
      (paletteOrbitCut_daggerTensor K pU N S).ε_unitary
      (fun f h => GeneratedReading.faithful_of_unitDetects hR _ (orbitCut_unit_ne_zero S) f h)).w A)
    (hid : CupIdentified (R.comp (paletteOrbitCut K pU N S)
      (paletteOrbitCut_daggerTensor K pU N S).map_adjoint (paletteOrbitCut_daggerTensor K pU N S).μ_unitary
      (paletteOrbitCut_daggerTensor K pU N S).ε_unitary
      (fun f h => GeneratedReading.faithful_of_unitDetects hR _ (orbitCut_unit_ne_zero S) f h)) R₂ ωR ω₂ w w) :
    CupStandard (orbitCutRegularFibre S squares R₂) ω₂ := by
  let := S.finiteLabels
  have : ∀ X Y : OCt, FiniteDimensional ℂ (X ⟶ Y) :=
    (orbitCut_pointedLabels (Mt) S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
      S.labels.tensorIso S.point squares).1
  have hTd := cutTail_daggerTensor K pU N S
  let : (Ψ₀ ⋙ cutTail K pU N S).Monoidal := monoidalCompOf _ _ inferInstance (cutTailMonoidal K pU N S)
  have : (Ψ₀ ⋙ cutTail K pU N S).Additive := additive_comp_of _ _ inferInstance (cutTail_additive K pU N S)
  have : (Ψ₀ ⋙ cutTail K pU N S).Linear ℂ := linear_comp_of _ _ inferInstance (cutTail_linear K pU N S)
  have hΨ : DaggerTensorFunctor d₁ (dCt) (Ψ₀ ⋙ cutTail K pU N S) := daggerTensor_comp_of hΨ₀ hTd
  have he := hTd.map_isometry he₀
  have he' := hTd.map_coisometry he₀'
  have hΨc := cup_map_comp Ψ₀ (cutTail K pU N S) ω₁
  have h₁ := congrArg (fun z => ε (cutTail K pU N S) ≫ (cutTail K pU N S).map z ≫ δ (cutTail K pU N S) _ _) hcup₀.symm
  have h₂ := cup_map_tensor (cutTail K pU N S) (ε Ψ₀ ≫ Ψ₀.map ω₁ ≫ δ Ψ₀ V₁ V₁) e₀
  have hcup := (paletteCut_readCup K pU N S R hR ωR).trans ((paletteCut_cup K pU N S (readCup R ωR)).trans
    (h₁.trans (h₂.trans (congrArg (· ≫ ((cutTail K pU N S).map e₀ ⊗ₘ (cutTail K pU N S).map e₀)) hΨc.symm))))
  exact cupStandard_of_unitaryLabels_identified (orbitRosterPointed S squares) (R.comp (paletteOrbitCut K pU N S)
      (paletteOrbitCut_daggerTensor K pU N S).map_adjoint (paletteOrbitCut_daggerTensor K pU N S).μ_unitary
      (paletteOrbitCut_daggerTensor K pU N S).ε_unitary
      (fun f h => GeneratedReading.faithful_of_unitDetects hR _ (orbitCut_unit_ne_zero S) f h)) ωR
    (Ψ₀ ⋙ cutTail K pU N S) hΨ ω₁ Ls hdec ((cutTail K pU N S).map e₀) he he' hcup R₂ ω₂ w hid.1 hid.2.1 hid.2.2.2.2
    (fun b l => (cut_cover K pU N S squares (Ψ₀.obj (Ls.obj b)) (lab b) (hlab b) l).choose)
    (fun b l => (cut_cover K pU N S squares (Ψ₀.obj (Ls.obj b)) (lab b) (hlab b) l).choose_spec.choose)
    (fun b l => (cut_cover K pU N S squares (Ψ₀.obj (Ls.obj b)) (lab b) (hlab b) l).choose_spec.choose_spec)

end Tail

end SymPlGH.Evaluation.Ordinary.Palette
