module

public import SymPlGH.Evaluation.Ordinary.Palette.StateCutPin
public import SymPlGH.Evaluation.Symmetric.SelectionLabelSplit

/-!
# The grade–label link at the pointed cut category from the pins of the grade reader

Lemmas 17.16 and 17.27. Let the even part of the grades of a structural pointed palette `C` be
opened along a central functor into a palette `P` carrying a reading of the palette with field lines on states,
and let a selected orbit of the completion carry the images of the invertible labels of the completed second
opening of `C`. Let every opened point `t` of the code have a grade `tg t` such that the pin of the grade reader
at `t` is a conjugated multiple of a conjugate of the image in `P` of the grade projector of `tg t` on an object
of `C`.

* At the pointed cut category the pinned grade reader at `t` splits through copies of the image of the label of
  `tg t` (`stateCut_pinnedSplit_of_pins`): the image of the grade projector splits so
  (`paletteOrbitCut_gradeSplit`), and the pinned reader is the image of its pin (`stateCut_pinned_split`).
* Hence the pinned reader at `t` has label support the roster shift by the label of `tg t`
  (`stateCut_gradeLabel_support`), and in the plain case these shifts compose by the group law of the grades
  (`stateCut_gradeShift_mul`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Ordinary.TypedRecord (LineLetter CompiledLetter)

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (Pd : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

variable {C : Type} [Category.{0} C] [MonoidalCategory C] [BraidedCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [RigidCategory C] [IsIdempotentComplete C]
  {Γ : Type} [CommGroup Γ] [Fintype Γ] {G : GradeProjectors C Γ} {T : G.toStructuralGrading.Balanced}
  {monodromy : ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom =
    ∑ a, ∑ b, T.phase a b • ((G.projection a).app X ⊗ₘ (G.projection b).app Y)}
  (Ssym : SymmetryInput G T monodromy)

attribute [local instance] gradeSplitInst1 gradeSplitInst2 gradeSplitInst3 gradeSplitInst4 gradeSplitInst5
  gradeSplitInst6 gradeSplitInst7 gradeSplitInst8 gradeSplitInst9 gradeSplitInst10 gradeSplitInst11

variable {P : Type} [Category.{0} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
  [MonoidalPreadditive P] [MonoidalLinear ℂ P] {paletteDagger : MonoidalDagger P}
  (A : C ⥤ P) [A.Monoidal] [A.Additive] [A.Linear ℂ]
  {J' : G.Even T ⥤ Center P} [J'.Braided] {dE : MonoidalDagger (G.Even T)}
  (Kf : DaggerFibre dE paletteDagger (centralImage J') Ssym.fib)
  (passageUnitary : ∀ (X : G.Even T) (Y : P), paletteDagger.adjoint (centralPassage J' X Y).hom =
    (centralPassage J' X Y).inv)
  (τ : centralImage J' ≅ centralImage (G.evenCenter T) ⋙ A) [NatTrans.IsMonoidal τ.hom]

attribute [local instance] readingCutOpenedMonoidal readingCutOpenedPreadditive readingCutOpenedLinear
  readingCutInclusion

variable (N : CStarNorm (daggerMonoidalOpened Kf passageUnitary).toComplexDagger) [hN : N.TensorContractive]

attribute [local instance] readingCutCompletedMonoidal readingCutCompletedPreadditive readingCutCompletedLinear
  readingCutToCompleted readingCutNKaroubiLinear readingCutNKaroubiMonoidal readingCutNKaroubiPreadditive
  readingCutNKaroubiMonoidalLinear readingCutProjectionMonoidal readingCutProjectionIncl
  readingCutDCProjectionMonoidal readingCutProjectionContractive readingCutProjectionCompleted
  readingCutProjectionCompletedPreadditive readingCutProjectionCompletedLinear readingCutProjectionToCompleted

variable (Sel : CompletedOrbitSelection (completedProjectionNorm N)
  (InvertibleLabel (Karoubi (Opened (centralImage (GradeProjectors.evenCenter G T)) Ssym.fib))))

attribute [local instance] readingCutResolves readingCutCongruence readingCutQuotientMonoidal
  readingCutQuotientProjection readingCutQuotientPreadditive readingCutQuotientLinear readingCutKaroubiMonoidal
  readingCutKaroubiLinear readingCutKaroubiPreadditive readingCutKaroubiMonoidalLinear
  readingCutCutProjectionMonoidal readingCutCutIncl paletteOrbitCutMonoidal
attribute [local instance] paletteOrbitCut_additive paletteOrbitCut_linear

variable (R : GeneratedReading paletteDagger (statePalette Pd words)) (hR : R.UnitDetects)
  {D : ℕ} (O : OpenedPoints paletteDagger (R.w (.letter none)) D)

/-- **The pinned grade reader splits at the pointed cut category through copies of the image of the label of
the grade of the point** (Section 17), when its pin at every opened point `t` is a conjugated
multiple of a conjugate of the image of the grade projector of `tg t`, the labels of the selected orbit are the
images of the invertible labels of the completed second opening, and the grade of labels has trivial kernel. -/
theorem stateCut_pinnedSplit_of_pins (hS : StructuralPointedPalette Ssym)
    (plain : ∀ a : InvertibleLabel (Karoubi (Opened (centralImage (GradeProjectors.evenCenter G T)) Ssym.fib)),
      (GradeProjectors.toStructuralGrading (GradeProjectors.karoubi (GradeProjectors.opened
        (GradeProjectors.evenCenter G T) Ssym.fib G (GradeProjectors.evenCenter_neutral G T)))).labelGrade
          (openedKaroubiUnit_scalarSimple (GradeProjectors.evenCenter G T) Ssym.fib) a = 1 → a = 1)
    (hL : ∀ x, Sel.labels.obj x = (completedProjectionFunctor (daggerMonoidalOpened Kf passageUnitary) N).obj
      ((IdempotentCompletion.liftFunctor (mapOpened (centralImage (GradeProjectors.evenCenter G T))
        (centralImage J') A τ Ssym.fib)).obj x.obj))
    (squares : ∀ {X Y : (completedProjectionNorm N).Completed} (f : X ⟶ Y),
      ∃ g : X ⟶ X, f ≫ (completedProjectionNorm N).dagger.adjoint f =
        g ≫ (completedProjectionNorm N).dagger.adjoint g)
    (tg : Fin D → Γ) (V : C)
    (hpin : ∀ t, ∃ (Y : P) (a : R.w (.letter (some CompiledLetter.even)) ⟶ Y) (c : ℂ) (u : Y ⟶ A.obj V)
      (v : A.obj V ⟶ Y) (b : Y ⟶ R.w (.letter (some CompiledLetter.even))),
      pin paletteDagger (R.G (stateReadA Pd words) ≫
          (R.e (.letter none) (.letter (some CompiledLetter.even))).hom) (O.pt t) =
        a ≫ (c • (u ≫ A.map ((G.projection (tg t)).app V) ≫ v)) ≫ b) :
    PinnedSplit Pd words Kf passageUnitary N Sel R hR O squares (fun s => gradeLabelOf Ssym hS (tg s)) :=
  letI := Sel.finiteLabels
  fun t => Exists.elim (hpin t) fun _ hY => Exists.elim hY fun a ha => Exists.elim ha fun c hc =>
    Exists.elim hc fun u hu => Exists.elim hu fun v hv => Exists.elim hv fun b hb =>
      Exists.elim (paletteOrbitCut_gradeSplit Ssym A Kf passageUnitary τ N Sel hS plain hL (tg t) V)
        fun n hn => Exists.elim hn fun π₁ hπ => Exists.elim hπ fun ι₁ h =>
          ⟨n, stateCut_pinned_split Pd words Kf passageUnitary N Sel R hR O
            (hFD := (orbitCut_pointedLabels (completedProjectionNorm N) Sel.dagger Sel.dagger_eq Sel.labels.obj
              Sel.labels.inverse Sel.labels.unitIso Sel.labels.tensorIso Sel.point squares).1)
            t a c u (A.map ((G.projection (tg t)).app V)) v b hb (gradeLabelOf Ssym hS (tg t)) π₁ ι₁ h⟩

/-- **The shifts of the roster by the labels of grades compose by the group law of the grades**, in the plain
case Lemmas 17.27 and 17.16: `σ_(g h) = σ_h ∘ σ_g`. -/
theorem stateCut_gradeShift_mul (hS : StructuralPointedPalette Ssym)
    (plain : ∀ a : InvertibleLabel (Karoubi (Opened (centralImage (GradeProjectors.evenCenter G T)) Ssym.fib)),
      (GradeProjectors.toStructuralGrading (GradeProjectors.karoubi (GradeProjectors.opened
        (GradeProjectors.evenCenter G T) Ssym.fib G (GradeProjectors.evenCenter_neutral G T)))).labelGrade
          (openedKaroubiUnit_scalarSimple (GradeProjectors.evenCenter G T) Ssym.fib) a = 1 → a = 1)
    (squares : ∀ {X Y : (completedProjectionNorm N).Completed} (f : X ⟶ Y),
      ∃ g : X ⟶ X, f ≫ (completedProjectionNorm N).dagger.adjoint f =
        g ≫ (completedProjectionNorm N).dagger.adjoint g) (g h : Γ) :
    letI := Sel.finiteLabels
    letI := completedUnitAction (completedProjectionNorm N) Sel.dagger Sel.dagger_eq Sel.labels.obj
      Sel.labels.inverse Sel.labels.unitIso Sel.labels.tensorIso
    rosterShift Sel (gradeLabelOf Ssym hS (g * h)) =
      rosterShift Sel (gradeLabelOf Ssym hS h) ∘ rosterShift Sel (gradeLabelOf Ssym hS g) :=
  (congrArg (rosterShift Sel) (gradeLabelOf_mul Ssym hS plain g h)).trans (rosterShift_mul Sel squares _ _)

/-- **The pinned grade reader has label support the roster shift by the label of the grade of the point** at the
pointed cut category Lemmas 17.16 and 17.27 and Theorem 17.23, when its pin at every opened point `t` is a
conjugated multiple of a conjugate of the image of the grade projector of `tg t`, the labels of the selected orbit
are the images of the invertible labels of the completed second opening, and the grade of labels has trivial
kernel. -/
theorem stateCut_gradeLabel_support (hS : StructuralPointedPalette Ssym)
    (plain : ∀ a : InvertibleLabel (Karoubi (Opened (centralImage (GradeProjectors.evenCenter G T)) Ssym.fib)),
      (GradeProjectors.toStructuralGrading (GradeProjectors.karoubi (GradeProjectors.opened
        (GradeProjectors.evenCenter G T) Ssym.fib G (GradeProjectors.evenCenter_neutral G T)))).labelGrade
          (openedKaroubiUnit_scalarSimple (GradeProjectors.evenCenter G T) Ssym.fib) a = 1 → a = 1)
    (hL : ∀ x, Sel.labels.obj x = (completedProjectionFunctor (daggerMonoidalOpened Kf passageUnitary) N).obj
      ((IdempotentCompletion.liftFunctor (mapOpened (centralImage (GradeProjectors.evenCenter G T))
        (centralImage J') A τ Ssym.fib)).obj x.obj))
    (squares : ∀ {X Y : (completedProjectionNorm N).Completed} (f : X ⟶ Y),
      ∃ g : X ⟶ X, f ≫ (completedProjectionNorm N).dagger.adjoint f =
        g ≫ (completedProjectionNorm N).dagger.adjoint g)
    (tg : Fin D → Γ) (V : C)
    (hpin : ∀ t, ∃ (Y : P) (a : R.w (.letter (some CompiledLetter.even)) ⟶ Y) (c : ℂ) (u : Y ⟶ A.obj V)
      (v : A.obj V ⟶ Y) (b : Y ⟶ R.w (.letter (some CompiledLetter.even))),
      pin paletteDagger (R.G (stateReadA Pd words) ≫
          (R.e (.letter none) (.letter (some CompiledLetter.even))).hom) (O.pt t) =
        a ≫ (c • (u ≫ A.map ((G.projection (tg t)).app V) ≫ v)) ≫ b)
    (t : Fin D) :
    letI := Sel.finiteLabels
    letI := completedUnitAction (completedProjectionNorm N) Sel.dagger Sel.dagger_eq Sel.labels.obj
      Sel.labels.inverse Sel.labels.unitIso Sel.labels.tensorIso
    letI := orbitRosterFintype Sel
    letI := Classical.decEq ((completedOrbitCutLabels (completedProjectionNorm N) Sel.dagger Sel.dagger_eq
      Sel.labels.obj Sel.labels.inverse Sel.labels.unitIso Sel.labels.tensorIso Sel.point).ArrowRoster
        (completedOrbitUnitPointChart (completedProjectionNorm N) Sel.dagger Sel.dagger_eq Sel.labels.obj
          Sel.labels.inverse Sel.labels.unitIso Sel.labels.tensorIso Sel.point))
    haveI : ∀ X Y : OrbitCut (completedProjectionNorm N) Sel.dagger Sel.dagger_eq Sel.labels.obj Sel.labels.inverse
        Sel.labels.unitIso Sel.labels.tensorIso Sel.point, FiniteDimensional ℂ (X ⟶ Y) :=
      (orbitCut_pointedLabels (completedProjectionNorm N) Sel.dagger Sel.dagger_eq Sel.labels.obj Sel.labels.inverse
        Sel.labels.unitIso Sel.labels.tensorIso Sel.point squares).1
    ((orbitPositiveLabels (completedProjectionNorm N) Sel.dagger Sel.dagger_eq Sel.labels.obj
      Sel.labels.inverse Sel.labels.unitIso Sel.labels.tensorIso Sel.point squares).pointed).LabelSupport
      ((stateCutReading Pd words Kf passageUnitary N Sel R hR).pinned
        (stateCutPoints Pd words Kf passageUnitary N Sel R hR O) (stateReadA Pd words) t)
      (rosterShift Sel (gradeLabelOf Ssym hS (tg t))) :=
  stateCut_readerSupport Pd words Kf passageUnitary N Sel R hR O squares (fun s => gradeLabelOf Ssym hS (tg s))
    (stateCut_pinnedSplit_of_pins Pd words Ssym A Kf passageUnitary τ N Sel R hR O hS plain hL squares tg V hpin) t

end SymPlGH.Evaluation.Ordinary.Palette
