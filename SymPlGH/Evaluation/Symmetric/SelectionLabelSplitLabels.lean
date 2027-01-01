module

public import SymPlGH.Evaluation.Symmetric.SelectionLabelSplit
public import SymPlGH.Evaluation.Symmetric.SelectionGradeSplitLabels
public import SymPlGH.Evaluation.Symmetric.GradeRangeSplitGraded

/-!
# The grade projectors split at the cut through labels of their grade

See Lemma 17.16 and Section 17. The grade projector of `g` on an object of the completed second opening is a finite sum
of terms through labels of grade `g` (`gradeProjection_split_graded`). Carried to the pointed cut category of a
selected orbit whose labels are the images of the invertible labels, the image of the grade projector of `g` on an
object of the structural palette is a finite sum of terms through the images of labels of grade `g`
(`paletteOrbitCut_gradeSplit_graded`). In the plain case these labels are all one label; outside it they are a label
and its fermionic partner.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger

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


/-- Splittings through objects equal to the `Z i` are splittings through the `Z i`. -/
theorem sumL_eqToHom {Q : Type*} [Category Q] [Preadditive Q] {Y : Q} {n : ℕ} {Z Z₀ : Fin n → Q}
    (e : ∀ i, Z i = Z₀ i) (π : ∀ i, Y ⟶ Z i) (ι : ∀ i, Z i ⟶ Y) :
    ∑ i, π i ≫ ι i = ∑ i, (π i ≫ eqToHom (e i)) ≫ (eqToHom (e i).symm ≫ ι i) :=
  Finset.sum_congr rfl fun i _ => by simp

/-- **A splitting at the cut through the images of labels along the comparison of the openings is a splitting through
the images of those labels at the cut.** -/
theorem paletteOrbitCut_split_of_labels (hL : ∀ x, Sel.labels.obj x =
    (completedProjectionFunctor (daggerMonoidalOpened Kf passageUnitary) N).obj
      ((IdempotentCompletion.liftFunctor (mapOpened (centralImage (GradeProjectors.evenCenter G T))
        (centralImage J') A τ Ssym.fib)).obj x.obj))
    (g : Γ) (V : C) {m : ℕ}
    (l : Fin m → InvertibleLabel (Karoubi (Opened (centralImage (GradeProjectors.evenCenter G T)) Ssym.fib)))
    (π₁ : ∀ i, (evenPaletteCut G T J' Ssym.fib (daggerMonoidalOpened Kf passageUnitary) N Sel).obj (A.obj V) ⟶
      (evenLabelCut G T A J' Ssym.fib τ (daggerMonoidalOpened Kf passageUnitary) N Sel).obj
        ((IdempotentCompletion.liftFunctor (𝟭 _)).obj (l i).obj))
    (ι₁ : ∀ i, (evenLabelCut G T A J' Ssym.fib τ (daggerMonoidalOpened Kf passageUnitary) N Sel).obj
        ((IdempotentCompletion.liftFunctor (𝟭 _)).obj (l i).obj) ⟶
      (evenPaletteCut G T J' Ssym.fib (daggerMonoidalOpened Kf passageUnitary) N Sel).obj (A.obj V))
    (h' : (evenPaletteCut G T J' Ssym.fib (daggerMonoidalOpened Kf passageUnitary) N Sel).map
      (A.map ((G.projection g).app V)) = ∑ i, π₁ i ≫ ι₁ i) :
    ∃ (π : ∀ i, (paletteOrbitCut Kf passageUnitary N Sel).obj (A.obj V) ⟶ orbitLabelCut Sel (l i))
      (ι : ∀ i, orbitLabelCut Sel (l i) ⟶ (paletteOrbitCut Kf passageUnitary N Sel).obj (A.obj V)),
      (paletteOrbitCut Kf passageUnitary N Sel).map (A.map ((G.projection g).app V)) = ∑ i, π i ≫ ι i :=
  ⟨fun i => π₁ i ≫ eqToHom (evenLabelCut_obj_label Ssym A Kf passageUnitary τ N Sel hL (l i)),
    fun i => eqToHom (evenLabelCut_obj_label Ssym A Kf passageUnitary τ N Sel hL (l i)).symm ≫ ι₁ i,
    h'.trans (sumL_eqToHom (fun i => evenLabelCut_obj_label Ssym A Kf passageUnitary τ N Sel hL (l i)) π₁ ι₁)⟩

/-- **The image at the pointed cut category of the grade projector of `g` is a finite sum of terms through the images
of labels of grade `g`** (Section 17), when the labels of the selected orbit are the images of the
invertible labels of the completed second opening. -/
theorem paletteOrbitCut_gradeSplit_graded (hS : StructuralPointedPalette Ssym)
    (hL : ∀ x, Sel.labels.obj x = (completedProjectionFunctor (daggerMonoidalOpened Kf passageUnitary) N).obj
      ((IdempotentCompletion.liftFunctor (mapOpened (centralImage (GradeProjectors.evenCenter G T))
        (centralImage J') A τ Ssym.fib)).obj x.obj))
    (g : Γ) (V : C) :
    ∃ (m : ℕ) (l : Fin m → InvertibleLabel (Karoubi (Opened (centralImage (GradeProjectors.evenCenter G T))
        Ssym.fib)))
      (π : ∀ i, (paletteOrbitCut Kf passageUnitary N Sel).obj (A.obj V) ⟶ orbitLabelCut Sel (l i))
      (ι : ∀ i, orbitLabelCut Sel (l i) ⟶ (paletteOrbitCut Kf passageUnitary N Sel).obj (A.obj V)),
      (∀ i, (GradeProjectors.toStructuralGrading (GradeProjectors.karoubi (GradeProjectors.opened
        (GradeProjectors.evenCenter G T) Ssym.fib G (GradeProjectors.evenCenter_neutral G T)))).labelGrade
          (openedKaroubiUnit_scalarSimple (GradeProjectors.evenCenter G T) Ssym.fib) (l i) = g) ∧
      (paletteOrbitCut Kf passageUnitary N Sel).map (A.map ((G.projection g).app V)) = ∑ i, π i ≫ ι i :=
  Exists.elim (gradeProjection_split_graded Ssym hS g
      ((toKaroubi _).obj ((inclusion (centralImage (GradeProjectors.evenCenter G T)) Ssym.fib).obj V)))
    fun m hm => Exists.elim hm fun l hl => Exists.elim hl fun π hπ => Exists.elim hπ fun ι h =>
      Exists.elim (evenPaletteCut_gradeSplitL G T A J' Ssym.fib τ (daggerMonoidalOpened Kf passageUnitary) N Sel
          g V (fun i => (IdempotentCompletion.liftFunctor (𝟭 _)).obj (l i).obj) π ι h.2)
        fun π₁ h₁ => Exists.elim h₁ fun ι₁ h' =>
          Exists.elim (paletteOrbitCut_split_of_labels Ssym A Kf passageUnitary τ N Sel hL g V l π₁ ι₁ h')
            fun π₂ h₂ => Exists.elim h₂ fun ι₂ h₃ => ⟨m, l, π₂, ι₂, h.1, h₃⟩

end SymPlGH.Evaluation.Symmetric
