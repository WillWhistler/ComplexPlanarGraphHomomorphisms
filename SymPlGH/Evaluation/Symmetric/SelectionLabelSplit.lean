module

public import SymPlGH.Evaluation.Symmetric.SelectionGradeSplit
public import SymPlGH.Evaluation.Symmetric.GradeRangeSplit
public import SymPlGH.Evaluation.Symmetric.OrbitCutShift
public import SymPlGH.Evaluation.Symmetric.ReadingOrbitCut

/-!
# The grade projectors of a structural palette split at the cut through the labels of their grades

See Lemmas 17.16 and 17.27. Let the even part of the grades of a structural pointed palette `C` be
opened along a central functor into a
palette `P`, with a dagger fibre with unitary passages and a tensor-contractive C⋆ norm, and let a selected orbit of
the completion of its projections carry the images of the invertible labels of the completed second opening of `C`.

In the plain case (the grade of labels has trivial kernel) every grade `g` has a label (`gradeLabelOf`), of grade
`g` (`gradeLabelOf_grade`), and the labels of grades multiply with the grades (`gradeLabelOf_mul`). The image at
the pointed cut category of the grade projector of `g` on an object of `C` splits through copies of the image of the
label of `g` (`paletteOrbitCut_gradeSplit`): the grade projector splits through that label in the completed second
opening (`gradeProjection_split`), hence at the cut through the image of the label along the comparison of the
openings (`evenPaletteCut_gradeSplit`), and that image is the label of the selected orbit.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger

/-- A splitting through `Z` is a splitting through any object equal to `Z`. -/
theorem sum_eqToHom {Q : Type*} [Category Q] [Preadditive Q] {Y Z Z' : Q} (e : Z = Z') {n : ℕ}
    (π : Fin n → (Y ⟶ Z)) (ι : Fin n → (Z ⟶ Y)) :
    ∑ j, π j ≫ ι j = ∑ j, (π j ≫ eqToHom e) ≫ (eqToHom e.symm ≫ ι j) := by
  subst e
  simp

variable {C : Type} [Category.{0} C] [MonoidalCategory C] [BraidedCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [RigidCategory C] [IsIdempotentComplete C]
  {Γ : Type} [CommGroup Γ] [Fintype Γ] {G : GradeProjectors C Γ} {T : G.toStructuralGrading.Balanced}
  {monodromy : ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom =
    ∑ a, ∑ b, T.phase a b • ((G.projection a).app X ⊗ₘ (G.projection b).app Y)}
  (Ssym : SymmetryInput G T monodromy)

attribute [local instance] gradeSplitInst1 gradeSplitInst2 gradeSplitInst3 gradeSplitInst4 gradeSplitInst5
  gradeSplitInst6 gradeSplitInst7 gradeSplitInst8 gradeSplitInst9 gradeSplitInst10 gradeSplitInst11

/-- **The label of a grade** in the completed second opening of a structural pointed palette. -/
def gradeLabelOf (hS : StructuralPointedPalette Ssym) (g : Γ) :
    InvertibleLabel (Karoubi (Opened (centralImage (GradeProjectors.evenCenter G T)) Ssym.fib)) :=
  Classical.choose (hS.2.1 g)

/-- The label of a grade has that grade. -/
theorem gradeLabelOf_grade (hS : StructuralPointedPalette Ssym) (g : Γ) :
    (GradeProjectors.toStructuralGrading (GradeProjectors.karoubi (GradeProjectors.opened
        (GradeProjectors.evenCenter G T) Ssym.fib G (GradeProjectors.evenCenter_neutral G T)))).labelGrade
          (openedKaroubiUnit_scalarSimple (GradeProjectors.evenCenter G T) Ssym.fib)
      (gradeLabelOf Ssym hS g) = g :=
  Classical.choose_spec (hS.2.1 g)

/-- **The labels of grades multiply with the grades**, in the plain case. -/
theorem gradeLabelOf_mul (hS : StructuralPointedPalette Ssym)
    (plain : ∀ a : InvertibleLabel (Karoubi (Opened (centralImage (GradeProjectors.evenCenter G T)) Ssym.fib)),
      (GradeProjectors.toStructuralGrading (GradeProjectors.karoubi (GradeProjectors.opened
        (GradeProjectors.evenCenter G T) Ssym.fib G (GradeProjectors.evenCenter_neutral G T)))).labelGrade
          (openedKaroubiUnit_scalarSimple (GradeProjectors.evenCenter G T) Ssym.fib) a = 1 → a = 1)
    (g h : Γ) :
    gradeLabelOf Ssym hS (g * h) = gradeLabelOf Ssym hS g * gradeLabelOf Ssym hS h :=
  label_eq_of_grade Ssym plain ((gradeLabelOf_grade Ssym hS (g * h)).trans
    (by rw [map_mul, gradeLabelOf_grade, gradeLabelOf_grade]))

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

/-- **The image of a label along the comparison of the openings is its image at the cut**, when the labels of
the selected orbit are the images of the invertible labels of the completed second opening. -/
theorem evenLabelCut_obj_label (hL : ∀ x, Sel.labels.obj x =
    (completedProjectionFunctor (daggerMonoidalOpened Kf passageUnitary) N).obj
      ((IdempotentCompletion.liftFunctor (mapOpened (centralImage (GradeProjectors.evenCenter G T))
        (centralImage J') A τ Ssym.fib)).obj x.obj))
    (y : InvertibleLabel (Karoubi (Opened (centralImage (GradeProjectors.evenCenter G T)) Ssym.fib))) :
    (evenLabelCut G T A J' Ssym.fib τ (daggerMonoidalOpened Kf passageUnitary) N Sel).obj
        ((IdempotentCompletion.liftFunctor (𝟭 _)).obj y.obj) = orbitLabelCut Sel y :=
  (congrArg (fun Z => (projectionIncl (completedOrbitMonoidalDagger (completedProjectionNorm N) Sel.dagger
    Sel.dagger_eq Sel.labels.obj Sel.labels.inverse Sel.labels.unitIso Sel.labels.tensorIso Sel.point)).obj
      ((CategoryTheory.Quotient.functor (closedOrbitRel (completedOrbitIdeal (completedProjectionNorm N)
        Sel.dagger Sel.dagger_eq Sel.labels.obj Sel.labels.inverse Sel.labels.unitIso Sel.labels.tensorIso
          Sel.point))).obj Z)) (hL y)).symm

/-- **A splitting at the cut through the image of a label along the comparison of the openings is a splitting
through the image of that label at the cut.** -/
theorem paletteOrbitCut_split_of_label (hL : ∀ x, Sel.labels.obj x =
    (completedProjectionFunctor (daggerMonoidalOpened Kf passageUnitary) N).obj
      ((IdempotentCompletion.liftFunctor (mapOpened (centralImage (GradeProjectors.evenCenter G T))
        (centralImage J') A τ Ssym.fib)).obj x.obj))
    (g : Γ) (V : C) (y : InvertibleLabel (Karoubi (Opened (centralImage (GradeProjectors.evenCenter G T)) Ssym.fib)))
    {m : ℕ} (π' : Fin m → ((evenPaletteCut G T J' Ssym.fib (daggerMonoidalOpened Kf passageUnitary) N Sel).obj (A.obj V)
        ⟶
      (evenLabelCut G T A J' Ssym.fib τ (daggerMonoidalOpened Kf passageUnitary) N Sel).obj
        ((IdempotentCompletion.liftFunctor (𝟭 _)).obj y.obj)))
    (ι' : Fin m → ((evenLabelCut G T A J' Ssym.fib τ (daggerMonoidalOpened Kf passageUnitary) N Sel).obj
        ((IdempotentCompletion.liftFunctor (𝟭 _)).obj y.obj) ⟶
      (evenPaletteCut G T J' Ssym.fib (daggerMonoidalOpened Kf passageUnitary) N Sel).obj (A.obj V)))
    (h' : (evenPaletteCut G T J' Ssym.fib (daggerMonoidalOpened Kf passageUnitary) N Sel).map
      (A.map ((G.projection g).app V)) = ∑ i, π' i ≫ ι' i) :
    ∃ (n : ℕ) (π : Fin n → ((paletteOrbitCut Kf passageUnitary N Sel).obj (A.obj V) ⟶ orbitLabelCut Sel y))
      (ι : Fin n → (orbitLabelCut Sel y ⟶ (paletteOrbitCut Kf passageUnitary N Sel).obj (A.obj V))),
      (paletteOrbitCut Kf passageUnitary N Sel).map (A.map ((G.projection g).app V)) = ∑ i, π i ≫ ι i :=
  ⟨m, fun i => π' i ≫ eqToHom (evenLabelCut_obj_label Ssym A Kf passageUnitary τ N Sel hL y),
    fun i => eqToHom (evenLabelCut_obj_label Ssym A Kf passageUnitary τ N Sel hL y).symm ≫ ι' i,
    h'.trans (sum_eqToHom (evenLabelCut_obj_label Ssym A Kf passageUnitary τ N Sel hL y) π' ι')⟩

/-- **A splitting at the cut through the image of the label of `g` along the comparison of the openings is a
splitting through the image of the label of `g` at the cut.** -/
theorem paletteOrbitCut_split_of_grade (hS : StructuralPointedPalette Ssym)
    (hL : ∀ x, Sel.labels.obj x = (completedProjectionFunctor (daggerMonoidalOpened Kf passageUnitary) N).obj
      ((IdempotentCompletion.liftFunctor (mapOpened (centralImage (GradeProjectors.evenCenter G T))
        (centralImage J') A τ Ssym.fib)).obj x.obj))
    (g : Γ) (V : C) {y : InvertibleLabel (Karoubi (Opened (centralImage (GradeProjectors.evenCenter G T)) Ssym.fib))}
    (hyx : y = gradeLabelOf Ssym hS g)
    {m : ℕ} (π' : Fin m → ((evenPaletteCut G T J' Ssym.fib (daggerMonoidalOpened Kf passageUnitary) N Sel).obj (A.obj V)
        ⟶
      (evenLabelCut G T A J' Ssym.fib τ (daggerMonoidalOpened Kf passageUnitary) N Sel).obj
        ((IdempotentCompletion.liftFunctor (𝟭 _)).obj y.obj)))
    (ι' : Fin m → ((evenLabelCut G T A J' Ssym.fib τ (daggerMonoidalOpened Kf passageUnitary) N Sel).obj
        ((IdempotentCompletion.liftFunctor (𝟭 _)).obj y.obj) ⟶
      (evenPaletteCut G T J' Ssym.fib (daggerMonoidalOpened Kf passageUnitary) N Sel).obj (A.obj V)))
    (h' : (evenPaletteCut G T J' Ssym.fib (daggerMonoidalOpened Kf passageUnitary) N Sel).map
      (A.map ((G.projection g).app V)) = ∑ i, π' i ≫ ι' i) :
    ∃ (n : ℕ) (π : Fin n → ((paletteOrbitCut Kf passageUnitary N Sel).obj (A.obj V) ⟶
        orbitLabelCut Sel (gradeLabelOf Ssym hS g)))
      (ι : Fin n → (orbitLabelCut Sel (gradeLabelOf Ssym hS g) ⟶
        (paletteOrbitCut Kf passageUnitary N Sel).obj (A.obj V))),
      (paletteOrbitCut Kf passageUnitary N Sel).map (A.map ((G.projection g).app V)) = ∑ i, π i ≫ ι i := by
  subst hyx
  exact paletteOrbitCut_split_of_label Ssym A Kf passageUnitary τ N Sel hL g V _ π' ι' h'

/-- **The image at the pointed cut category of the grade projector of `g` on an object of the structural
palette splits through copies of the image of the label of `g`** (Section 17), when the
labels of the selected orbit are the images of the invertible labels of the completed second opening and the grade
of labels has trivial kernel. -/
theorem paletteOrbitCut_gradeSplit (hS : StructuralPointedPalette Ssym)
    (plain : ∀ a : InvertibleLabel (Karoubi (Opened (centralImage (GradeProjectors.evenCenter G T)) Ssym.fib)),
      (GradeProjectors.toStructuralGrading (GradeProjectors.karoubi (GradeProjectors.opened
        (GradeProjectors.evenCenter G T) Ssym.fib G (GradeProjectors.evenCenter_neutral G T)))).labelGrade
          (openedKaroubiUnit_scalarSimple (GradeProjectors.evenCenter G T) Ssym.fib) a = 1 → a = 1)
    (hL : ∀ x, Sel.labels.obj x = (completedProjectionFunctor (daggerMonoidalOpened Kf passageUnitary) N).obj
      ((IdempotentCompletion.liftFunctor (mapOpened (centralImage (GradeProjectors.evenCenter G T))
        (centralImage J') A τ Ssym.fib)).obj x.obj))
    (g : Γ) (V : C) :
    ∃ (n : ℕ) (π : Fin n → ((paletteOrbitCut Kf passageUnitary N Sel).obj (A.obj V) ⟶
        orbitLabelCut Sel (gradeLabelOf Ssym hS g)))
      (ι : Fin n → (orbitLabelCut Sel (gradeLabelOf Ssym hS g) ⟶
        (paletteOrbitCut Kf passageUnitary N Sel).obj (A.obj V))),
      (paletteOrbitCut Kf passageUnitary N Sel).map (A.map ((G.projection g).app V)) = ∑ i, π i ≫ ι i :=
  Exists.elim (gradeProjection_split Ssym hS plain g
      ((toKaroubi _).obj ((inclusion (centralImage (GradeProjectors.evenCenter G T)) Ssym.fib).obj V)))
    fun x hx => Exists.elim hx fun n hn => Exists.elim hn fun π hπ => Exists.elim hπ fun ι hι =>
      Exists.elim (evenPaletteCut_gradeSplit G T A J' Ssym.fib τ (daggerMonoidalOpened Kf passageUnitary) N Sel
          (fun z => (GradeProjectors.toStructuralGrading (GradeProjectors.karoubi
            (GradeProjectors.opened (GradeProjectors.evenCenter G T) Ssym.fib G
              (GradeProjectors.evenCenter_neutral G T)))).labelGrade
                (openedKaroubiUnit_scalarSimple (GradeProjectors.evenCenter G T) Ssym.fib) z = g)
          g V ⟨x, hι.1, n, π, ι, hι.2⟩)
        fun y hy => Exists.elim hy.2 fun _ hm => Exists.elim hm fun π' hπ' => Exists.elim hπ' fun ι' h' =>
          paletteOrbitCut_split_of_grade Ssym A Kf passageUnitary τ N Sel hS hL g V
            (label_eq_of_grade Ssym plain ((show (GradeProjectors.toStructuralGrading (GradeProjectors.karoubi
              (GradeProjectors.opened (GradeProjectors.evenCenter G T) Ssym.fib G
                (GradeProjectors.evenCenter_neutral G T)))).labelGrade
                  (openedKaroubiUnit_scalarSimple (GradeProjectors.evenCenter G T) Ssym.fib) y = g from hy.1).trans
              (gradeLabelOf_grade Ssym hS g).symm)) π' ι' h'

end SymPlGH.Evaluation.Symmetric
