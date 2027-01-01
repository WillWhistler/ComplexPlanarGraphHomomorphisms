module

public import SymPlGH.Evaluation.Ordinary.Palette.CutLoopWeights
public import SymPlGH.Evaluation.Ordinary.Palette.StatePaletteCentre

/-!
# The closures of the COPY cup of the strand by the scaled pins at the cut

Lemma 17.15 (with the right closure `tr(X) := ω^*(X ⊗ I) ω`, so that `tr(P̂_a) = d`) and Lemma 17.16.

A dagger tensor functor carries the closure of a cup by a whiskered endomorphism to the closure of the transported cup
(`closure_map`), and the closure of the read cup of a reading to that of the composite reading (`readingClosure_comp`).

The COPY cup of the strand, the unit followed by the adjoint of the product (`stateCupA`), reads in the palette with
the extras as the included cup of the unit component conjugated by the identifications of the strand ranges, and the
scaled pins as the included grade projectors so conjugated. On the unit component the native cup of the strand is the
COPY cup when the native pairing of the strand is the identity (`strandCup_eq_copy`), with closure `d` against every
grade projector (`OpenedGrades.closure`). Hence the closures of the read COPY cup by the scaled pins are `d` in the
palette with the extras (`statePalette_cupClosure`) and at the pointed cut category of a selected orbit
(`stateCut_cupClosure`).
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
open Functor.LaxMonoidal (ε μ)
open Functor.OplaxMonoidal (η δ)
open scoped Matrix Kronecker

/-! ## Closures carried by dagger tensor functors -/

section Generic

universe u₁ v₁ u₂ v₂

variable {Q : Type u₁} [Category.{v₁} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q]
  {Q' : Type u₂} [Category.{v₂} Q'] [Preadditive Q'] [Linear ℂ Q'] [MonoidalCategory Q']
  [MonoidalPreadditive Q'] [MonoidalLinear ℂ Q']
  {d : MonoidalDagger Q} {d' : MonoidalDagger Q'} (Φ : Q ⥤ Q') [Φ.Monoidal] [Φ.Additive] [Φ.Linear ℂ]
  (hΦ : DaggerTensorFunctor d d' Φ)

include hΦ in
/-- **A dagger tensor functor carries the closure of a cup by a whiskered endomorphism.** -/
theorem closure_map {X Y : Q} (c : 𝟙_ Q ⟶ X ⊗ Y) (p : X ⟶ X) (z : ℂ)
    (h : c ≫ (p ▷ Y) ≫ d.adjoint c = z • 𝟙 _) :
    (ε Φ ≫ Φ.map c ≫ δ Φ X Y) ≫ (Φ.map p ▷ Φ.obj Y) ≫ d'.adjoint (ε Φ ≫ Φ.map c ≫ δ Φ X Y) = z • 𝟙 _ := by
  have hμ : d'.adjoint (δ Φ X Y) = μ Φ X Y := by
    have e := hΦ.μ_unitary X Y
    rw [Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv] at e
    rw [← e, d'.adjoint_adjoint]
  have hε : d'.adjoint (ε Φ) = η Φ := by
    have e := hΦ.ε_unitary
    rwa [Functor.Monoidal.εIso_hom, Functor.Monoidal.εIso_inv] at e
  rw [d'.adjoint_comp, d'.adjoint_comp, hμ, ← hΦ.map_adjoint, hε]
  simp only [Category.assoc]
  rw [Functor.LaxMonoidal.μ_natural_left_assoc, Functor.Monoidal.δ_μ_assoc, ← Φ.map_comp_assoc,
    ← Φ.map_comp_assoc]
  rw [show (c ≫ (p ▷ Y)) ≫ d.adjoint c = z • 𝟙 _ by rw [Category.assoc]; exact h]
  rw [Functor.map_smul, CategoryTheory.Functor.map_id, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
    Functor.Monoidal.ε_η]

variable {L : Type} {F : Alphabet L} (R : GeneratedReading d F)
  (faithful : ∀ {X Y : Word L} (f : F.homSpan X Y), Φ.map (R.G f) = 0 → R.G f = 0)

include hΦ in
/-- **The closure of the read cup of a reading is carried to the composite reading.** -/
theorem readingClosure_comp {Ab A : Word L} (ω : F.homSpan .empty (.tensor Ab A)) (pr : R.w Ab ⟶ R.w Ab) (z : ℂ)
    (h : (R.e₀.inv ≫ R.G ω) ≫ ((R.e Ab A).hom ≫ (pr ▷ R.w A) ≫ (R.e Ab A).inv) ≫
      d.adjoint (R.e₀.inv ≫ R.G ω) = z • 𝟙 _) :
    ((R.comp Φ hΦ.map_adjoint hΦ.μ_unitary hΦ.ε_unitary faithful).e₀.inv ≫
        (R.comp Φ hΦ.map_adjoint hΦ.μ_unitary hΦ.ε_unitary faithful).G ω) ≫
      (((R.comp Φ hΦ.map_adjoint hΦ.μ_unitary hΦ.ε_unitary faithful).e Ab A).hom ≫
        (Φ.map pr ▷ (R.comp Φ hΦ.map_adjoint hΦ.μ_unitary hΦ.ε_unitary faithful).w A) ≫
          ((R.comp Φ hΦ.map_adjoint hΦ.μ_unitary hΦ.ε_unitary faithful).e Ab A).inv) ≫
      d'.adjoint ((R.comp Φ hΦ.map_adjoint hΦ.μ_unitary hΦ.ε_unitary faithful).e₀.inv ≫
        (R.comp Φ hΦ.map_adjoint hΦ.μ_unitary hΦ.ε_unitary faithful).G ω) = z • 𝟙 _ := by
  have he : d.adjoint (R.e Ab A).hom = (R.e Ab A).inv := R.e_unitary Ab A
  have h' : (R.e₀.inv ≫ R.G ω ≫ (R.e Ab A).hom) ≫ (pr ▷ R.w A) ≫
      d.adjoint (R.e₀.inv ≫ R.G ω ≫ (R.e Ab A).hom) = z • 𝟙 _ := by
    rw [show R.e₀.inv ≫ R.G ω ≫ (R.e Ab A).hom = (R.e₀.inv ≫ R.G ω) ≫ (R.e Ab A).hom from
      (Category.assoc _ _ _).symm, d.adjoint_comp, he]
    simpa only [Category.assoc] using h
  have key := closure_map Φ hΦ (R.e₀.inv ≫ R.G ω ≫ (R.e Ab A).hom) pr z h'
  have hμ : d'.adjoint (δ Φ (R.w Ab) (R.w A)) = μ Φ (R.w Ab) (R.w A) := by
    have e := hΦ.μ_unitary (R.w Ab) (R.w A)
    rw [Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv] at e
    rw [← e, d'.adjoint_adjoint]
  change ((ε Φ ≫ Φ.map R.e₀.inv) ≫ Φ.map (R.G ω)) ≫ ((Φ.map (R.e Ab A).hom ≫ δ Φ (R.w Ab) (R.w A)) ≫
      (Φ.map pr ▷ Φ.obj (R.w A)) ≫ (μ Φ (R.w Ab) (R.w A) ≫ Φ.map (R.e Ab A).inv)) ≫
      d'.adjoint ((ε Φ ≫ Φ.map R.e₀.inv) ≫ Φ.map (R.G ω)) = z • 𝟙 _
  rw [← key]
  simp only [Functor.map_comp, d'.adjoint_comp, hμ, Category.assoc]
  rw [← hΦ.map_adjoint (R.e Ab A).hom, he]

include hΦ in
/-- **The closure of a cup conjugated into a dagger tensor functor**: if the unit, the product and an endomorphism
read as images under `Φ` conjugated by a unitary `In`, `Out`, the closure of the read cup `unit ≫ product*` by the
read endomorphism is the closure in the source. -/
theorem closure_conj {S : Q} {B : Q'} (In : B ⟶ Φ.obj S) (Out : Φ.obj S ⟶ B) (hOI : Out ≫ In = 𝟙 _)
    (hadj : d'.adjoint In = Out) (u : 𝟙_ Q ⟶ S) (m : S ⊗ S ⟶ S) (p : S ⟶ S) (z : ℂ)
    (hclos : (u ≫ d.adjoint m) ≫ (p ▷ S) ≫ d.adjoint (u ≫ d.adjoint m) = z • 𝟙 _)
    (unitR : 𝟙_ Q' ⟶ B) (mulR : B ⊗ B ⟶ B) (pinR : B ⟶ B)
    (hu : unitR = (ε Φ ≫ Φ.map u) ≫ Out) (hm : mulR = (In ⊗ₘ In) ≫ (μ Φ S S ≫ Φ.map m) ≫ Out)
    (hp : pinR = In ≫ Φ.map p ≫ Out) :
    (unitR ≫ d'.adjoint mulR) ≫ (pinR ▷ B) ≫ d'.adjoint (unitR ≫ d'.adjoint mulR) = z • 𝟙 _ := by
  have hadjOut : d'.adjoint Out = In := by rw [← hadj, d'.adjoint_adjoint]
  have hμ : d'.adjoint (μ Φ S S) = δ Φ S S := by
    have e := hΦ.μ_unitary S S
    rwa [Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv] at e
  have hW : unitR ≫ d'.adjoint mulR = (ε Φ ≫ Φ.map (u ≫ d.adjoint m) ≫ δ Φ S S) ≫ (Out ⊗ₘ Out) := by
    rw [hu, hm, d'.adjoint_comp, d'.adjoint_comp, d'.adjoint_comp, hadjOut, ← hΦ.map_adjoint, hμ,
      DaggerKaroubi.adjoint_tensor d', hadj]
    simp only [Category.assoc, Functor.map_comp]
    rw [reassoc_of% hOI]
  have hmid : (Out ⊗ₘ Out) ≫ (pinR ▷ B) ≫ (In ⊗ₘ In) = Φ.map p ▷ Φ.obj S := by
    rw [hp, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    simp only [Category.assoc, Category.id_comp]
    rw [reassoc_of% hOI, hOI, Category.comp_id, tensorHom_id]
  rw [hW, d'.adjoint_comp (ε Φ ≫ Φ.map (u ≫ d.adjoint m) ≫ δ Φ S S), DaggerKaroubi.adjoint_tensor d', hadjOut]
  calc ((ε Φ ≫ Φ.map (u ≫ d.adjoint m) ≫ δ Φ S S) ≫ (Out ⊗ₘ Out)) ≫ (pinR ▷ B) ≫ (In ⊗ₘ In) ≫
        d'.adjoint (ε Φ ≫ Φ.map (u ≫ d.adjoint m) ≫ δ Φ S S)
      = (ε Φ ≫ Φ.map (u ≫ d.adjoint m) ≫ δ Φ S S) ≫ ((Out ⊗ₘ Out) ≫ (pinR ▷ B) ≫ (In ⊗ₘ In)) ≫
          d'.adjoint (ε Φ ≫ Φ.map (u ≫ d.adjoint m) ≫ δ Φ S S) := by simp only [Category.assoc]
    _ = z • 𝟙 _ := by rw [hmid]; exact closure_map Φ hΦ (u ≫ d.adjoint m) p z hclos

end Generic

/-! ## The COPY cup of the strand -/

section Cup

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))

/-- **The COPY cup of the strand**: its unit followed by the adjoint of its product. -/
def stateCupA : (statePalette P words).homSpan .empty (.tensor αA αA) :=
  ⟨(stateMulA P words).1ᴴ * (stateUnitA P words).1,
    (statePalette P words).comp_mem (stateUnitA P words).2
      ((statePalette P words).adjoint_mem (stateMulA P words).2)⟩

universe u v

/-- **In every reading the COPY cup reads as the read unit followed by the adjoint of the read product.** -/
theorem stateCupA_read {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
    [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
    (R : GeneratedReading d (statePalette P words)) :
    R.e₀.inv ≫ R.G (stateCupA P words) ≫ (R.e αA αA).hom =
      unitReadA P words R ≫ d.adjoint (mulReadA P words R) := by
  have h1 : R.G (stateCupA P words) = R.G (stateUnitA P words) ≫ d.adjoint (R.G (stateMulA P words)) := by
    rw [← R.G_adjoint, ← R.G_comp]
    rfl
  have he : d.adjoint (R.e αA αA).inv = (R.e αA αA).hom := by rw [← R.e_unitary, d.adjoint_adjoint]
  rw [h1, unitReadA, mulReadA, d.adjoint_comp, he]
  simp only [Category.assoc]

end Cup

/-- **The native cup of the strand is its COPY cup** when the native pairing of the strand letter is the identity:
`Σ_i e_i ⊗ e_i` is the unit followed by the coordinate COPY. -/
theorem strandCup_eq_copy {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} (hpair : Φ.duals.pair () = Equiv.refl _)
    (cmem : copyMatrix (Fin (F₁.dim ())) ∈ F₁.homSpan (.letter ()) (.tensor (.letter ()) (.letter ())))
    (umem : (fun (_ : Fin (F₁.dim ())) (_ : Unit) => (1 : ℂ)) ∈ F₁.homSpan .empty (.letter ())) :
    strandCup Φ = strandUnit Φ umem ≫ strandCopy Φ cmem := by
  apply TypedFamily.rread_injective
  rw [TypedFamily.rread_comp]
  have h1 : Φ.rread (strandCopy Φ cmem) = copyMatrix (Fin (F₁.dim ())) := rfl
  have h2 : Φ.rread (strandUnit Φ umem) = SymPlGH.Evaluation.Ordinary.unitMatrix (n := F₁.dim ()) := rfl
  have h3 : Φ.rread (strandCup Φ) = coevM (Φ.duals.pair ()) := rfl
  rw [h1, h2, h3, hpair]
  exact SymPlGH.Evaluation.Ordinary.coev_eq

/-! ## The closures in the palette with the extras -/

section PaletteClosure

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
attribute [local instance] OpenedGrades.group OpenedGrades.fintype OpenedGrades.decEq
attribute [local instance] to_ext_component_additive to_ext_component_linear

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))
set_option quotPrecheck false in
local notation "Rχ" => statePaletteReading P words Kc hG char D₁
set_option quotPrecheck false in
local notation "dχ" => paletteDagger₂ (stateDatum P words Kc hG char)
set_option quotPrecheck false in
local notation "Txχ" => toExtComponent (stateDatum P words Kc hG char)
set_option quotPrecheck false in
local notation "pIχ" => projectionIncl (component₂Dagger (stateDatum P words Kc hG char))
set_option quotPrecheck false in
local notation "Inχ" => stateStrandIn P words Kc hG char
set_option quotPrecheck false in
local notation "Outχ" => stateStrandOut P words Kc hG char
set_option quotPrecheck false in
local notation "sχ" => (toComponent (stateDatum P words Kc hG char)).obj Kc.openedStrand
set_option quotPrecheck false in
local notation "cχ" => Kc.inComponent (stateDatum P words Kc hG char) (strandCup Φ)

variable (G : Kc.OpenedGrades (stateDatum P words Kc hG char)) (hK : Kin.code = codePK P.atoms)
  [RigidCategory (UnitPalette (stateDatum P words Kc hG char))]
  [IsIdempotentComplete (UnitPalette (stateDatum P words Kc hG char))]

include G in
set_option maxHeartbeats 400000 in
/-- **The included COPY cup of the unit component has closure `d` against the included grade projectors** in the
component with the extras, when the native pairing of the strand is the identity. -/
theorem componentCup_closure (hpair : Φ.duals.pair () = Equiv.refl _) (g : G.Γ) :
    ((Txχ).map (componentUnitA P words Kc hG char G) ≫
        (component₂Dagger (stateDatum P words Kc hG char)).adjoint ((Txχ).map (componentMulA P words Kc hG char G))) ≫
      ((Txχ).map ((G.grades.projection g).app sχ) ▷ (Txχ).obj sχ) ≫
      (component₂Dagger (stateDatum P words Kc hG char)).adjoint
        ((Txχ).map (componentUnitA P words Kc hG char G) ≫
          (component₂Dagger (stateDatum P words Kc hG char)).adjoint ((Txχ).map (componentMulA P words Kc hG char G))) =
      (G.d : ℂ) • 𝟙 _ := by
  have hcU : Kc.inComponent (stateDatum P words Kc hG char) (strandUnit Φ G.unit_mem) ≫
      (Kc.componentDagger (stateDatum P words Kc hG char)).adjoint (componentMulA P words Kc hG char G) = cχ := by
    rw [componentMulA, (Kc.componentDagger (stateDatum P words Kc hG char)).adjoint_adjoint,
      strandCup_eq_copy hpair G.copy_mem G.unit_mem, OpenedGrades.inComponent_comp]
  have hT : (Txχ).map (componentUnitA P words Kc hG char G) ≫
      (component₂Dagger (stateDatum P words Kc hG char)).adjoint ((Txχ).map (componentMulA P words Kc hG char G)) =
      (Txχ).map cχ := by
    rw [← toExtComponent_adjoint, ← (Txχ).map_comp]
    exact congrArg (Txχ).map hcU
  have hcl : (Txχ).map cχ ≫ ((Txχ).map ((G.grades.projection g).app sχ) ▷ (Txχ).obj sχ) ≫
      (component₂Dagger (stateDatum P words Kc hG char)).adjoint ((Txχ).map cχ) = (G.d : ℂ) • 𝟙 _ := by
    have e1 := (toExtComponent_whiskerRight (stateDatum P words Kc hG char) ((G.grades.projection g).app sχ) sχ).symm
    have e2 := (toExtComponent_adjoint (χ := stateDatum P words Kc hG char) cχ).symm
    have e3 : (Txχ).map cχ ≫ (Txχ).map ((G.grades.projection g).app sχ ▷ sχ) ≫
        (Txχ).map ((Kc.componentDagger (stateDatum P words Kc hG char)).adjoint cχ) =
        (Txχ).map (cχ ≫ ((G.grades.projection g).app sχ ▷ sχ) ≫
          (Kc.componentDagger (stateDatum P words Kc hG char)).adjoint cχ) :=
      (congrArg ((Txχ).map cχ ≫ ·) ((Txχ).map_comp _ _).symm).trans ((Txχ).map_comp _ _).symm
    have e4 := congrArg (Txχ).map (G.closure g)
    have e5 : (Txχ).map ((G.d : ℂ) • 𝟙 ((toComponent (stateDatum P words Kc hG char)).obj (𝟙_ Φ.Ranges))) =
        (G.d : ℂ) • 𝟙 _ :=
      (Functor.map_smul _ _ _).trans (congrArg ((G.d : ℂ) • ·) ((Txχ).map_id _))
    exact (congrArg₂ (fun a b => (Txχ).map cχ ≫ a ≫ b) e1 e2).trans (e3.trans (e4.trans e5))
  exact (congrArg (fun Wc => Wc ≫ ((Txχ).map ((G.grades.projection g).app sχ) ▷ (Txχ).obj sχ) ≫
    (component₂Dagger (stateDatum P words Kc hG char)).adjoint Wc) hT).trans hcl

/-- **The closures of the read COPY cup of the strand by the scaled pins are `d`** in the palette with the
extras (Lemma 17.15): the read cup is the included COPY cup of the unit component, which is its native cup,
conjugated by the identifications of the strand ranges, and the scaled pins are the included grade projectors
so conjugated. -/
theorem statePalette_cupClosure (hr : Kin.reader = codeReader P.atoms) (hlabel : Function.Surjective G.label)
    (hpair : Φ.duals.pair () = Equiv.refl _) (t : Fin (Fintype.card Kc.Point)) :
    ((Rχ).e₀.inv ≫ (Rχ).G (stateCupA P words)) ≫
      (((Rχ).e αA αA).hom ≫ ((((Real.sqrt G.d : ℝ) : ℂ) • statePinA P words (Rχ)
          (statePalettePoints P words Kc hG char D₁ hK) t) ▷ (Rχ).w αA) ≫ ((Rχ).e αA αA).inv) ≫
      (dχ).adjoint ((Rχ).e₀.inv ≫ (Rχ).G (stateCupA P words)) = (G.d : ℂ) • 𝟙 _ :=
  (readClosure_eq (Rχ) (stateCupA P words) _).trans
    ((congrArg (fun Wc => Wc ≫ ((((Real.sqrt G.d : ℝ) : ℂ) • statePinA P words (Rχ)
          (statePalettePoints P words Kc hG char D₁ hK) t) ▷ (Rχ).w αA) ≫ (dχ).adjoint Wc)
        (stateCupA_read P words (Rχ))).trans
      (closure_conj pIχ (projectionIncl_daggerTensor (component₂Dagger (stateDatum P words Kc hG char)))
        Inχ Outχ (stateStrandOut_comp_in P words Kc hG char)
        (stateStrandIn_adjoint P words Kc hG char)
        ((Txχ).map (componentUnitA P words Kc hG char G)) ((Txχ).map (componentMulA P words Kc hG char G))
        ((Txχ).map ((G.grades.projection (tagGrade P words Kc hG char G hlabel t)).app sχ)) (G.d : ℂ)
        (componentCup_closure P words Kc hG char G hpair (tagGrade P words Kc hG char G hlabel t))
        (unitReadA P words (Rχ)) (mulReadA P words (Rχ))
        ((((Real.sqrt G.d : ℝ) : ℂ) • statePinA P words (Rχ) (statePalettePoints P words Kc hG char D₁ hK) t))
        (statePalette_unitReadA P words Kc hG char D₁ G) (statePalette_mulReadA P words Kc hG char D₁ G)
        (statePalette_pinA_incl P words Kc hG char D₁ G hK hr hlabel t)))

end PaletteClosure

end SymPlGH.Evaluation.Ordinary.Palette
