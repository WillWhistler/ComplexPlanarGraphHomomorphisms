module

public import SymPlGH.Evaluation.Ordinary.Palette.StateCutGradeLabel
public import SymPlGH.Evaluation.Symmetric.SelectionLabelSplitLabels

/-!
# The grade–label link at the pointed cut category through labels of the grade

Lemmas 17.16 and 17.27. The image at the pointed cut category of the grade projector of `g` is a
finite sum of terms through the images of
labels of grade `g` (`paletteOrbitCut_gradeSplit_graded`). So the pinned grade reader of the strand at an opened point
`t` is a finite sum of terms through the images of labels of the grade of `t` (`stateCut_pinnedSplit_graded`), and it
kills every arrow into a label that is not the roster shift of the source label by a label of that grade
(`stateCut_gradeLabel_support_graded`, from `PointedLabels.LabelSupport.of_split_shifts`). Outside the plain case these
labels are a label and its fermionic partner.
-/

@[expose] public section

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory

namespace PointedLabels

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q] [MonoidalPreadditive Q]
  {d : MonoidalDagger Q} {Lab : Type} {P : PointedLabels d Lab}

/-- **An endomorphism splitting through objects shifting the labels kills every arrow into a label that none of the
shifts reaches.** -/
theorem LabelSupport.of_split_shifts {W : Q} {f : W ⟶ W} {n : ℕ} (X : Fin n → Q) (σ : Fin n → Lab → Lab)
    (π : ∀ i, W ⟶ X i) (ι : ∀ i, X i ⟶ W) (hf : f = ∑ i, π i ≫ ι i) (hX : ∀ i, P.ShiftsLabels (X i) (σ i))
    (a c : Lab) (u : P.obj a ⟶ W ⊗ P.obj c) (hc : ∀ i, c ≠ σ i a) : u ≫ (f ▷ P.obj c) = 0 := by
  rw [hf, CategoryTheory.sum_whiskerRight, Preadditive.comp_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [comp_whiskerRight, ← Category.assoc, hX i a c (u ≫ (π i ▷ P.obj c)) (hc i), Limits.zero_comp]

end PointedLabels

end SymPlGH.Evaluation.Symmetric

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


/-- Mapping a conjugated multiple of an arrow that splits through a family of objects. -/
theorem map_conj_splitL {Q Q₂ : Type*} [Category Q] [Preadditive Q] [Linear ℂ Q] [Category Q₂] [Preadditive Q₂]
    [Linear ℂ Q₂] (F : Q ⥤ Q₂) [F.Linear ℂ] {X Y Y' : Q} {n : ℕ} {Z : Fin n → Q₂} (a : X ⟶ Y) (c : ℂ)
    (u : Y ⟶ Y') (f : Y' ⟶ Y') (v : Y' ⟶ Y) (b : Y ⟶ X) (π : ∀ j, F.obj Y' ⟶ Z j) (ι : ∀ j, Z j ⟶ F.obj Y')
    (h : F.map f = ∑ j, π j ≫ ι j) :
    F.map (a ≫ (c • (u ≫ f ≫ v)) ≫ b) =
      ∑ j, (c • (F.map a ≫ F.map u ≫ π j)) ≫ (ι j ≫ F.map v ≫ F.map b) := by
  rw [F.map_comp, F.map_comp, F.map_smul, F.map_comp, F.map_comp, h]
  simp only [Linear.smul_comp, Linear.comp_smul, Preadditive.sum_comp, Preadditive.comp_sum, Finset.smul_sum,
    Category.assoc]

/-- **The pinned grade reader is a finite sum at the pointed cut category of terms through the images of labels of the
grade of the point** (Lemma 17.16), when its pin at every opened point `t` is a conjugated multiple of a
conjugate of the image of the grade projector of `tg t`, and the labels of the selected orbit are the images of the
invertible labels. -/
theorem stateCut_pinnedSplit_graded (hS : StructuralPointedPalette Ssym)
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
    ∃ (m : ℕ) (l : Fin m → InvertibleLabel (Karoubi (Opened (centralImage (GradeProjectors.evenCenter G T))
        Ssym.fib)))
      (π : ∀ i, (stateCutReading Pd words Kf passageUnitary N Sel R hR).w (.letter (some CompiledLetter.even)) ⟶
        orbitLabelCut Sel (l i))
      (ι : ∀ i, orbitLabelCut Sel (l i) ⟶
        (stateCutReading Pd words Kf passageUnitary N Sel R hR).w (.letter (some CompiledLetter.even))),
      (∀ i, (GradeProjectors.toStructuralGrading (GradeProjectors.karoubi (GradeProjectors.opened
        (GradeProjectors.evenCenter G T) Ssym.fib G (GradeProjectors.evenCenter_neutral G T)))).labelGrade
          (openedKaroubiUnit_scalarSimple (GradeProjectors.evenCenter G T) Ssym.fib) (l i) = tg t) ∧
      (stateCutReading Pd words Kf passageUnitary N Sel R hR).pinned
          (stateCutPoints Pd words Kf passageUnitary N Sel R hR O) (stateReadA Pd words) t = ∑ i, π i ≫ ι i :=
  letI := Sel.finiteLabels
  Exists.elim (hpin t) fun _ hY => Exists.elim hY fun a ha => Exists.elim ha fun c hc =>
    Exists.elim hc fun u hu => Exists.elim hu fun v hv => Exists.elim hv fun b hb =>
      Exists.elim (paletteOrbitCut_gradeSplit_graded Ssym A Kf passageUnitary τ N Sel hS hL (tg t) V)
        fun m hm => Exists.elim hm fun l hl' => Exists.elim hl' fun π hπ => Exists.elim hπ fun ι hh =>
          ⟨m, l, _, _, hh.1, (stateCut_pinned_pin Pd words Kf passageUnitary N Sel R hR O
            (hFD := (orbitCut_pointedLabels (completedProjectionNorm N) Sel.dagger Sel.dagger_eq Sel.labels.obj
              Sel.labels.inverse Sel.labels.unitIso Sel.labels.tensorIso Sel.point squares).1) t).trans
            ((congrArg (paletteOrbitCut Kf passageUnitary N Sel).map hb).trans
              (map_conj_splitL (paletteOrbitCut Kf passageUnitary N Sel) a c u _ v b π ι hh.2))⟩

/-- **The pinned grade reader of the strand kills every arrow into a label that is not the roster shift of the source
label by a label of the grade of the point** at the pointed cut category Theorem 17.23 and Lemma 17.27. -/
theorem stateCut_gradeLabel_support_graded (hS : StructuralPointedPalette Ssym)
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
    ∀ (a c : OrbitRoster Sel)
      (w : ((orbitPositiveLabels (completedProjectionNorm N) Sel.dagger Sel.dagger_eq Sel.labels.obj
        Sel.labels.inverse Sel.labels.unitIso Sel.labels.tensorIso Sel.point squares).pointed).obj a ⟶
        (stateCutReading Pd words Kf passageUnitary N Sel R hR).w (.letter (some CompiledLetter.even)) ⊗
          ((orbitPositiveLabels (completedProjectionNorm N) Sel.dagger Sel.dagger_eq Sel.labels.obj
            Sel.labels.inverse Sel.labels.unitIso Sel.labels.tensorIso Sel.point squares).pointed).obj c),
      (∀ y : InvertibleLabel (Karoubi (Opened (centralImage (GradeProjectors.evenCenter G T)) Ssym.fib)),
        (GradeProjectors.toStructuralGrading (GradeProjectors.karoubi (GradeProjectors.opened
          (GradeProjectors.evenCenter G T) Ssym.fib G (GradeProjectors.evenCenter_neutral G T)))).labelGrade
            (openedKaroubiUnit_scalarSimple (GradeProjectors.evenCenter G T) Ssym.fib) y = tg t →
          c ≠ rosterShift Sel y a) →
      w ≫ ((stateCutReading Pd words Kf passageUnitary N Sel R hR).pinned
        (stateCutPoints Pd words Kf passageUnitary N Sel R hR O) (stateReadA Pd words) t ▷
          ((orbitPositiveLabels (completedProjectionNorm N) Sel.dagger Sel.dagger_eq Sel.labels.obj
            Sel.labels.inverse Sel.labels.unitIso Sel.labels.tensorIso Sel.point squares).pointed).obj c) = 0 :=
  fun a c w hc =>
    Exists.elim (stateCut_pinnedSplit_graded Pd words Ssym A Kf passageUnitary τ N Sel R hR O hS hL squares tg V
      hpin t) fun _ hm => Exists.elim hm fun l hl' => Exists.elim hl' fun π hπ => Exists.elim hπ fun ι hh =>
      PointedLabels.LabelSupport.of_split_shifts _ (fun i => rosterShift Sel (l i)) π ι hh.2
        (fun i => orbitLabelCut_shifts Sel squares (l i)) a c w (fun i => hc (l i) (hh.1 i))

end SymPlGH.Evaluation.Ordinary.Palette
