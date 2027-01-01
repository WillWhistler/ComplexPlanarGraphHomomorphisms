module

public import SymPlGH.Evaluation.Ordinary.Palette.StateCutGradeLabelGraded
public import SymPlGH.Evaluation.Ordinary.Palette.CutRosterFermionPoint
public import SymPlGH.Evaluation.Ordinary.Palette.StateCutPinLaws
public import SymPlGH.Evaluation.Symmetric.RosterPairAction
public import SymPlGH.Literature.CompactOpeningNeutralKernelFermion

/-!
# The scaled pins at the cut are supported at the unit points of the roster shifts

Lemma 17.27,
Lemma 17.16 and Theorem 17.23. The pinned grade
reader of an opened point `t` at the pointed cut category kills every arrow into a roster label that is not the
roster shift of the source by a label of the grade of `t` (`stateCut_gradeLabel_support_graded`). Outside the plain
case the labels of one grade are a label `τ t` and its product with the neutral fermion `fl`
(`StructuralGrading.labelGrade_eq_fermion`), and when the unit actions agree on `fl` the roster shift by `fl` keeps
the left unit point (`rosterLeftPoint_shift_of_central`). So the scaled pin of `t` kills every arrow into a roster
label whose left unit point is not that of the roster shift by `τ t` (`stateCut_gradeOf_support_point`), the support
used by the averages of the loop weights (`stateCut_cupWeight_average_of_val`).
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


local notation "actC" => completedUnitAction (completedProjectionNorm N) Sel.dagger Sel.dagger_eq Sel.labels.obj
  Sel.labels.inverse Sel.labels.unitIso Sel.labels.tensorIso

/-- **The pinned grade reader of an opened point at the cut kills every arrow into a roster label whose left unit point
is not that of the roster shift by a label of the grade of the point**, at pointed labels equal to the positive labels
of the cut Lemmas 17.27 and 17.16: the labels of one grade are a label `τ t` and its product with
the neutral fermion `fl`, and the roster shift by `fl` keeps the left unit point when the unit actions agree on
`fl`. -/
theorem stateCut_pinned_support_point (hS : StructuralPointedPalette Ssym)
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
    {fl : InvertibleLabel (Karoubi (Opened (centralImage (GradeProjectors.evenCenter G T)) Ssym.fib))}
    (hf : (GradeProjectors.toStructuralGrading (GradeProjectors.karoubi (GradeProjectors.opened
          (GradeProjectors.evenCenter G T) Ssym.fib G (GradeProjectors.evenCenter_neutral G T)))).NeutralFermion
        (openedKaroubiBalancedOfMonodromySum (GradeProjectors.evenCenter G T) Ssym.fib T G
          (GradeProjectors.evenCenter_neutral G T) (GradeProjectors.evenCenter_neutral G T)
          (GradeProjectors.evenCenter_even G T) (G.evenCenter_passage T) monodromy)
        (openedKaroubiUnit_scalarSimple (GradeProjectors.evenCenter G T) Ssym.fib) fl)
    (hcent : OrbitUnitCentral Sel (Sel.labels.obj fl))
    (τl : Fin D → InvertibleLabel (Karoubi (Opened (centralImage (GradeProjectors.evenCenter G T)) Ssym.fib)))
    (hτl : ∀ t, (GradeProjectors.toStructuralGrading (GradeProjectors.karoubi (GradeProjectors.opened
        (GradeProjectors.evenCenter G T) Ssym.fib G (GradeProjectors.evenCenter_neutral G T)))).labelGrade
          (openedKaroubiUnit_scalarSimple (GradeProjectors.evenCenter G T) Ssym.fib) (τl t) = tg t)
    (t : Fin D) (PL : PointedLabels (orbitCutDagger (completedProjectionNorm N) Sel.dagger Sel.dagger_eq
      Sel.labels.obj Sel.labels.inverse Sel.labels.unitIso Sel.labels.tensorIso Sel.point) (OrbitRoster Sel))
    (hPL : letI := Sel.finiteLabels
      letI := (actC)
      letI := orbitRosterFintype Sel
      letI := Classical.decEq ((completedOrbitCutLabels (completedProjectionNorm N) Sel.dagger Sel.dagger_eq
        Sel.labels.obj Sel.labels.inverse Sel.labels.unitIso Sel.labels.tensorIso Sel.point).ArrowRoster
          (completedOrbitUnitPointChart (completedProjectionNorm N) Sel.dagger Sel.dagger_eq Sel.labels.obj
            Sel.labels.inverse Sel.labels.unitIso Sel.labels.tensorIso Sel.point))
      PL = (orbitPositiveLabels (completedProjectionNorm N) Sel.dagger Sel.dagger_eq Sel.labels.obj
        Sel.labels.inverse Sel.labels.unitIso Sel.labels.tensorIso Sel.point squares).pointed)
    (x b : OrbitRoster Sel)
    (hb : rosterLeftPoint Sel b ≠
      rosterLeftPoint Sel (letI := Sel.finiteLabels; letI := (actC); rosterShift Sel (τl t) x)) :
    haveI := orbitCut_finiteHomsAt Ssym Kf passageUnitary N Sel squares
    ∀ w : PL.obj x ⟶
        (stateCutReading Pd words Kf passageUnitary N Sel R hR).w (.letter (some CompiledLetter.even)) ⊗ PL.obj b,
      w ≫ ((stateCutReading Pd words Kf passageUnitary N Sel R hR).pinned
        (stateCutPoints Pd words Kf passageUnitary N Sel R hR O) (stateReadA Pd words) t ▷ PL.obj b) = 0 := by
  intro w
  subst hPL
  let := Sel.finiteLabels
  let := (actC)
  exact stateCut_gradeLabel_support_graded Pd words Ssym A Kf passageUnitary τ N Sel R hR O hS hL squares tg V
    hpin t x b w fun y hy hbe => by
      rcases StructuralGrading.labelGrade_eq_fermion _ hS.2.2.1 hf (hy.trans (hτl t).symm) with e | e
      · subst e
        exact hb (congrArg (rosterLeftPoint Sel) hbe)
      · apply hb
        rw [hbe, e, mul_comm, ← rosterShift_comp Sel squares fl (τl t) x]
        exact rosterLeftPoint_shift_of_central Sel fl hcent _

/-- **The scaled pin of an opened point at the cut kills every arrow into a roster label whose left unit point is not
that of the roster shift by a label of the grade of the point** (Lemmas 17.27 and 17.16): the
scaled pin is the scaled pinned grade reader (`stateCut_pinned_support_point` at the roster cuts). -/
theorem stateCut_gradeOf_support_point (hS : StructuralPointedPalette Ssym)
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
    {fl : InvertibleLabel (Karoubi (Opened (centralImage (GradeProjectors.evenCenter G T)) Ssym.fib))}
    (hf : (GradeProjectors.toStructuralGrading (GradeProjectors.karoubi (GradeProjectors.opened
          (GradeProjectors.evenCenter G T) Ssym.fib G (GradeProjectors.evenCenter_neutral G T)))).NeutralFermion
        (openedKaroubiBalancedOfMonodromySum (GradeProjectors.evenCenter G T) Ssym.fib T G
          (GradeProjectors.evenCenter_neutral G T) (GradeProjectors.evenCenter_neutral G T)
          (GradeProjectors.evenCenter_even G T) (G.evenCenter_passage T) monodromy)
        (openedKaroubiUnit_scalarSimple (GradeProjectors.evenCenter G T) Ssym.fib) fl)
    (hcent : OrbitUnitCentral Sel (Sel.labels.obj fl))
    (τl : Fin D → InvertibleLabel (Karoubi (Opened (centralImage (GradeProjectors.evenCenter G T)) Ssym.fib)))
    (hτl : ∀ t, (GradeProjectors.toStructuralGrading (GradeProjectors.karoubi (GradeProjectors.opened
        (GradeProjectors.evenCenter G T) Ssym.fib G (GradeProjectors.evenCenter_neutral G T)))).labelGrade
          (openedKaroubiUnit_scalarSimple (GradeProjectors.evenCenter G T) Ssym.fib) (τl t) = tg t)
    (c : ℂ) (t : Fin D) (x b : OrbitRoster Sel)
    (hb : rosterLeftPoint Sel b ≠
      rosterLeftPoint Sel (letI := Sel.finiteLabels; letI := (actC); rosterShift Sel (τl t) x)) :
    haveI := orbitCut_finiteHomsAt Ssym Kf passageUnitary N Sel squares
    ∀ w : (orbitRosterPointed Sel squares).obj x ⟶
        (stateCutReading Pd words Kf passageUnitary N Sel R hR).w (.letter (some CompiledLetter.even)) ⊗
          (orbitRosterPointed Sel squares).obj b,
      w ≫ (stateCutGradeOf Pd words Ssym Kf passageUnitary N Sel R hR O c t ▷
        (orbitRosterPointed Sel squares).obj b) = 0 := by
  have := orbitCut_finiteHomsAt Ssym Kf passageUnitary N Sel squares
  intro w
  have h0 := stateCut_pinned_support_point Pd words Ssym A Kf passageUnitary τ N Sel R hR O hS hL squares tg V hpin
    hf hcent τl hτl t (orbitRosterPointed Sel squares) rfl x b hb w
  have hX := (stateCut_gradeOf_eq Pd words Ssym Kf passageUnitary N Sel R hR O c t).trans
    (congrArg (c • ·) (GeneratedReading.pinned_eq_pin (R := stateCutReading Pd words Kf passageUnitary N Sel R hR)
      (O := stateCutPoints Pd words Kf passageUnitary N Sel R hR O) (rd := stateReadA Pd words) (t := t)).symm)
  exact (congrArg (fun z => w ≫ (z ▷ (orbitRosterPointed Sel squares).obj b)) hX).trans
    ((congrArg (w ≫ ·) (MonoidalLinear.smul_whiskerRight c _ _)).trans
      ((Linear.comp_smul _ _ _ w c _).trans ((congrArg (c • ·) h0).trans (smul_zero c))))

end SymPlGH.Evaluation.Ordinary.Palette
