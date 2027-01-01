module

public import SymPlGH.Evaluation.Ordinary.Palette.StateCutCupClosure
public import SymPlGH.Evaluation.Ordinary.Palette.StateCutGradeTags
public import SymPlGH.Evaluation.Ordinary.Palette.CutRosterCount

/-!
# The weights of the COPY cup of the strand at a selected orbit average over the roster

Theorem 17.1 and Lemmas 17.15, 17.16 and 17.19.

Let the even part of the grades of a structural pointed palette be opened along a central functor into a palette with
field lines on states, completed in a tensor-contractive C⋆ norm, and let a selected orbit of the completion be cut to
its pointed cut category, with a reading of the palette whose nonzero read maps generate the unit and opened points of
the code letter.

* The closures of the read COPY cup of the strand by the images at the cut of the scaled pins are the closures in the
  palette (`stateCut_cupClosure_of`): the functor to the cut is a dagger tensor functor.
* Let the images of the scaled pins be grade factors of the tags of `A`, the one of the opened point `t` supported at
  the roster shift by `τ t` for a bijection `τ` onto the labels, each closing the read COPY cup to `z`. The shift by
  `τ t` moves the left unit point by `(τ t)⁻¹`, so as `t` runs over the opened points the left unit points of the shifts
  of `x` cover the unit points equally often (`rosterLeftPoint_shift_fibre_card`), as do the left unit points of all
  roster labels (`rosterLeftPoint_fibre_card`). Hence for every cup identified with the read COPY cup by unitaries on
  its two factors, the weighted sum of every function of the left unit point is `D z` times its average over the
  roster, `D` the number of opened points (`stateCut_cupWeight_average_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Symmetric.CodeOpeningData SymPlGH.CompactOpening
open SymPlGH.Tensor.Opening SymPlGH.ComplexDagger SymPlGH.Evaluation.Structural
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open scoped Matrix Kronecker

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))

section SelCut

variable {C : Type} [Category.{0} C] [MonoidalCategory C] [BraidedCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [RigidCategory C] [IsIdempotentComplete C]
  {Γ : Type} [CommGroup Γ] [Fintype Γ] {G : GradeProjectors C Γ} {T : G.toStructuralGrading.Balanced}
  {monodromy : ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom =
    ∑ a, ∑ b, T.phase a b • ((G.projection a).app X ⊗ₘ (G.projection b).app Y)}
  (Ssym : SymmetryInput G T monodromy)

variable {Pc : Type} [Category.{0} Pc] [Preadditive Pc] [Linear ℂ Pc] [MonoidalCategory Pc]
  [MonoidalPreadditive Pc] [MonoidalLinear ℂ Pc] {paletteDagger : MonoidalDagger Pc}
  {J' : G.Even T ⥤ Center Pc} [J'.Braided] {dE : MonoidalDagger (G.Even T)}
  (Kf : DaggerFibre dE paletteDagger (centralImage J') Ssym.fib)
  (passageUnitary : ∀ (X : G.Even T) (Y : Pc), paletteDagger.adjoint (centralPassage J' X Y).hom =
    (centralPassage J' X Y).inv)

attribute [local instance] readingCutOpenedMonoidal readingCutOpenedPreadditive readingCutOpenedLinear
  readingCutInclusion

variable (N : CStarNorm (daggerMonoidalOpened Kf passageUnitary).toComplexDagger) [hN : N.TensorContractive]

attribute [local instance] readingCutCompletedMonoidal readingCutCompletedPreadditive readingCutCompletedLinear
  readingCutToCompleted readingCutNKaroubiLinear readingCutNKaroubiMonoidal readingCutNKaroubiPreadditive
  readingCutNKaroubiMonoidalLinear readingCutProjectionMonoidal readingCutProjectionIncl
  readingCutDCProjectionMonoidal readingCutProjectionContractive readingCutProjectionCompleted
  readingCutProjectionCompletedPreadditive readingCutProjectionCompletedLinear readingCutProjectionToCompleted

variable {Ab : Type} [Group Ab] (Sel : CompletedOrbitSelection (completedProjectionNorm N) Ab)

attribute [local instance] readingCutResolves readingCutCongruence readingCutQuotientMonoidal
  readingCutQuotientProjection readingCutQuotientPreadditive readingCutQuotientLinear readingCutKaroubiMonoidal
  readingCutKaroubiLinear readingCutKaroubiPreadditive readingCutKaroubiMonoidalLinear
  readingCutCutProjectionMonoidal readingCutCutIncl paletteOrbitCutMonoidal
attribute [local instance] paletteOrbitCut_additive paletteOrbitCut_linear

variable (R : GeneratedReading paletteDagger (statePalette P words)) (hR : R.UnitDetects)
  {D : ℕ} (O : OpenedPoints paletteDagger (R.w (.letter none)) D)

set_option quotPrecheck false in
local notation "SR" => stateCutReading P words Kf passageUnitary N Sel R hR
set_option quotPrecheck false in
local notation "dC" => orbitCutDagger (completedProjectionNorm N) Sel.dagger Sel.dagger_eq Sel.labels.obj
  Sel.labels.inverse Sel.labels.unitIso Sel.labels.tensorIso Sel.point
set_option quotPrecheck false in
local notation "actC" => completedUnitAction (completedProjectionNorm N) Sel.dagger Sel.dagger_eq Sel.labels.obj
  Sel.labels.inverse Sel.labels.unitIso Sel.labels.tensorIso

/-- **The closures of the read COPY cup of the strand by the images of the scaled pins at the pointed cut
category are its closures in the palette** (Lemmas 17.15 and 17.16): the functor to the cut is a dagger tensor
functor. -/
theorem stateCut_cupClosure_of (c z : ℂ)
    (hpal : ∀ t, (R.e₀.inv ≫ R.G (stateCupA P words)) ≫
      ((R.e αA αA).hom ≫ ((c • statePinA P words R O t) ▷ R.w αA) ≫ (R.e αA αA).inv) ≫
        paletteDagger.adjoint (R.e₀.inv ≫ R.G (stateCupA P words)) = z • 𝟙 _) (t : Fin D) :
    ((SR).e₀.inv ≫ (SR).G (stateCupA P words)) ≫
      (((SR).e αA αA).hom ≫ (stateCutGradeOf P words Ssym Kf passageUnitary N Sel R hR O c t ▷ (SR).w αA) ≫
        ((SR).e αA αA).inv) ≫ (dC).adjoint ((SR).e₀.inv ≫ (SR).G (stateCupA P words)) = z • 𝟙 _ :=
  readingClosure_comp (paletteOrbitCut Kf passageUnitary N Sel) (paletteOrbitCut_daggerTensor Kf passageUnitary N Sel)
    R (fun f h => GeneratedReading.faithful_of_unitDetects hR _ (orbitCut_unit_ne_zero Sel) f h)
    (stateCupA P words) _ _ (hpal t)

/-- **The weights of a cup identified with the read COPY cup of the strand at a selected orbit average over
the roster** (Lemmas 17.15, 17.16 and 17.19): if the images of the scaled pins are grade factors of the tags
of `A`, the one of `t` supported at the roster shift by `τ t` for a bijection `τ` onto the labels, closing the
read COPY cup to `z` in the palette, then for a reading `R₂` at the cut and a cup `ω₂` whose cup state is
carried by unitaries `u`, `v` on its factors to the cut state of the read COPY cup, the weighted sum of every
function of the left unit point is `D z` times its average over the roster. -/
theorem stateCut_cupWeight_average_of
    (squares : ∀ {X Y : (completedProjectionNorm N).Completed} (f : X ⟶ Y),
      ∃ g : X ⟶ X, f ≫ (completedProjectionNorm N).dagger.adjoint f =
        g ≫ (completedProjectionNorm N).dagger.adjoint g)
    (c z : ℂ) {shift : Fin D → OrbitRoster Sel → OrbitRoster Sel}
    (HG : haveI := orbitCut_finiteHomsAt Ssym Kf passageUnitary N Sel squares
      GradeTagsA P words (SR) (orbitRosterPointed Sel squares)
        (stateCutGradeOf P words Ssym Kf passageUnitary N Sel R hR O c) shift)
    (τ : Fin D → Ab) (hτ : Function.Bijective τ)
    (hshift : ∀ t a, shift t a = (letI := Sel.finiteLabels; letI := (actC); rosterShift Sel (τ t) a))
    (hpal : ∀ t, (R.e₀.inv ≫ R.G (stateCupA P words)) ≫
      ((R.e αA αA).hom ≫ ((c • statePinA P words R O t) ▷ R.w αA) ≫ (R.e αA αA).inv) ≫
        paletteDagger.adjoint (R.e₀.inv ≫ R.G (stateCupA P words)) = z • 𝟙 _)
    {L₂ : Type} {F₂ : Alphabet L₂} (R₂ : GeneratedReading (dC) F₂) {Ab₂ A₂ : Word L₂}
    (ω₂ : F₂.homSpan .empty (.tensor Ab₂ A₂)) (u : R₂.w Ab₂ ⟶ (SR).w αA) (v : R₂.w A₂ ⟶ (SR).w αA)
    (hid : CupIdentified (SR) R₂ (stateCupA P words) ω₂ u v) (x : OrbitRoster Sel) (f : OrbitPoint Sel → ℂ) :
    haveI := orbitCut_finiteHomsAt Ssym Kf passageUnitary N Sel squares
    ∑ b, cupWeight (d := dC) (orbitRosterPointed Sel squares) R₂ ω₂ x b * f (rosterLeftPoint Sel b) =
      ((Fintype.card (Fin D) : ℂ) * z) * ((Fintype.card (OrbitRoster Sel) : ℂ)⁻¹ * ∑ b, f (rosterLeftPoint Sel b)) := by
  have := orbitCut_finiteHomsAt Ssym Kf passageUnitary N Sel squares
  classical
  let := Sel.finiteLabels
  let := (actC)
  let : Fintype (OrbitPoint Sel) := (Set.finite_range (fun a => a • Sel.point)).fintype
  have : Nonempty (OrbitPoint Sel) := ⟨⟨Sel.point, MulAction.mem_orbit_self _⟩⟩
  have key := cupWeight_average_of_unitary (d := dC) (orbitRosterPointed Sel squares) (SR) R₂ (stateCupA P words) ω₂
    u v hid (stateCutGradeOf P words Ssym Kf passageUnitary N Sel R hR O c)
    (fun g h => by
      split_ifs with hgh
      · subst hgh
        exact HG.idem g
      · exact HG.orth g h hgh)
    HG.adj HG.total x (fun t => shift t x) (fun g b hb w => HG.supp g x b w hb) z
    (stateCut_cupClosure_of P words Ssym Kf passageUnitary N Sel R hR O c z hpal) (rosterLeftPoint Sel) _ _
    (rosterLeftPoint_shift_fibre_card Sel τ hτ x (fun g => shift g x) (fun g => hshift g x))
    (rosterLeftPoint_fibre_card Sel squares) (rosterLeftPoint_fibre_card_pos Sel) f
  exact key


/-- **The weights of a cup identified with the read COPY cup of the strand at a selected orbit average over
the roster when the scaled pins are supported at the roster labels with the unit point of a shift**
(Lemmas 17.15, 17.16 and 17.19): as `stateCut_cupWeight_average_of`, for orthogonal self-adjoint images of the scaled
pins summing to the identity, the one of `t` killing every arrow from `x` to a roster label whose left unit
point is not that of the roster shift `shift t x`, when the left unit points of the shifts cover the unit
points equally often. -/
theorem stateCut_cupWeight_average_of_val
    (squares : ∀ {X Y : (completedProjectionNorm N).Completed} (f : X ⟶ Y),
      ∃ g : X ⟶ X, f ≫ (completedProjectionNorm N).dagger.adjoint f =
        g ≫ (completedProjectionNorm N).dagger.adjoint g)
    (c z : ℂ)
    (hidem : ∀ g h, stateCutGradeOf P words Ssym Kf passageUnitary N Sel R hR O c g ≫
      stateCutGradeOf P words Ssym Kf passageUnitary N Sel R hR O c h =
        if g = h then stateCutGradeOf P words Ssym Kf passageUnitary N Sel R hR O c g else 0)
    (hadj : ∀ g, (dC).adjoint (stateCutGradeOf P words Ssym Kf passageUnitary N Sel R hR O c g) =
      stateCutGradeOf P words Ssym Kf passageUnitary N Sel R hR O c g)
    (htot : ∑ g, stateCutGradeOf P words Ssym Kf passageUnitary N Sel R hR O c g = 𝟙 _)
    {shift : Fin D → OrbitRoster Sel → OrbitRoster Sel} (x : OrbitRoster Sel) [DecidableEq (OrbitPoint Sel)]
    (nΓ : ℕ) (hcard : ∀ p, (Finset.univ.filter fun t => rosterLeftPoint Sel (shift t x) = p).card = nΓ)
    (hsupp : haveI := orbitCut_finiteHomsAt Ssym Kf passageUnitary N Sel squares
      ∀ t (b : OrbitRoster Sel), rosterLeftPoint Sel b ≠ rosterLeftPoint Sel (shift t x) →
        ∀ w : (orbitRosterPointed Sel squares).obj x ⟶ (SR).w αA ⊗ (orbitRosterPointed Sel squares).obj b,
          w ≫ (stateCutGradeOf P words Ssym Kf passageUnitary N Sel R hR O c t ▷
            (orbitRosterPointed Sel squares).obj b) = 0)
    (hpal : ∀ t, (R.e₀.inv ≫ R.G (stateCupA P words)) ≫
      ((R.e αA αA).hom ≫ ((c • statePinA P words R O t) ▷ R.w αA) ≫ (R.e αA αA).inv) ≫
        paletteDagger.adjoint (R.e₀.inv ≫ R.G (stateCupA P words)) = z • 𝟙 _)
    {L₂ : Type} {F₂ : Alphabet L₂} (R₂ : GeneratedReading (dC) F₂) {Ab₂ A₂ : Word L₂}
    (ω₂ : F₂.homSpan .empty (.tensor Ab₂ A₂)) (u : R₂.w Ab₂ ⟶ (SR).w αA) (v : R₂.w A₂ ⟶ (SR).w αA)
    (hid : CupIdentified (SR) R₂ (stateCupA P words) ω₂ u v) (f : OrbitPoint Sel → ℂ) :
    haveI := orbitCut_finiteHomsAt Ssym Kf passageUnitary N Sel squares
    ∑ b, cupWeight (d := dC) (orbitRosterPointed Sel squares) R₂ ω₂ x b * f (rosterLeftPoint Sel b) =
      ((Fintype.card (Fin D) : ℂ) * z) * ((Fintype.card (OrbitRoster Sel) : ℂ)⁻¹ * ∑ b, f (rosterLeftPoint Sel b)) := by
  have := orbitCut_finiteHomsAt Ssym Kf passageUnitary N Sel squares
  classical
  let := Sel.finiteLabels
  let := (actC)
  let : Fintype (OrbitPoint Sel) := (Set.finite_range (fun a => a • Sel.point)).fintype
  have : Nonempty (OrbitPoint Sel) := ⟨⟨Sel.point, MulAction.mem_orbit_self _⟩⟩
  exact cupWeight_average_of_unitary_of_val (d := dC) (orbitRosterPointed Sel squares) (SR) R₂ (stateCupA P words)
    ω₂ u v hid (stateCutGradeOf P words Ssym Kf passageUnitary N Sel R hR O c) hidem hadj htot x (fun t => shift t x)
    (rosterLeftPoint Sel) (fun t b hb w => hsupp t b hb w) z
    (stateCut_cupClosure_of P words Ssym Kf passageUnitary N Sel R hR O c z hpal) _ _
    hcard (rosterLeftPoint_fibre_card Sel squares) (rosterLeftPoint_fibre_card_pos Sel) f

end SelCut

end SymPlGH.Evaluation.Ordinary.Palette
