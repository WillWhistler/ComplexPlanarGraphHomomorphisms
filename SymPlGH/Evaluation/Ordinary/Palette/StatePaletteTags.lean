module

public import SymPlGH.Evaluation.Ordinary.Palette.StateCutTags
public import SymPlGH.Evaluation.Ordinary.Palette.StateGradeLabel
public import SymPlGH.Evaluation.Symmetric.RosterAction

/-!
# The grade pins of the record in the palette with the extras

Theorem 17.23 (on `A` the physical grade is read with its constant chosen so that capping by the code counit gives
the identity; on crossing a strand from right to left its prescribed permutation is used, in the other direction its
inverse. This is the invertible action of a physical grade), Lemma 17.19 and Theorem 17.23,
Lemma 17.16.

In the palette with the extras, the grade reader of the strand pinned at the opened point of a grade is `1/√d` times
the conjugated grade projector (`statePalette_pin_grade`): scaled by `√d` it is a conjugate of the included grade
projector by the unitary identification of the strand ranges (`statePalette_pinA_conj`), so the scaled pins are a
complete family of orthogonal self-adjoint idempotents (`statePalette_pinA_idem`, `statePalette_pinA_orth`,
`statePalette_pinA_adj`, `statePalette_pinA_total`). In the plain case the grades act on the roster of a selected
orbit by the roster shifts of their labels (`stateCutAction`).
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
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter CompiledRoles TypedRecordTables)
open SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs
open scoped Matrix Kronecker

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))

/-! ## The grade pins of the palette with the extras -/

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
attribute [local instance] OpenedGrades.group OpenedGrades.fintype OpenedGrades.decEq

variable {Φ : TypedFamily (liftAlph L P.hdiag P.frt)} {Kin : Structural.CodeOpeningInput Φ.passage}
  (Kc : CodeOpeningData Φ Kin)
  (hG : ∀ A, PassesExtras (Φ := Φ) (E := LineExtra P words) (t := lineExtraMat P words)
    ((centralImage Kc.J).obj A))
  (char : letI := (Kc.extensionOfPassing (LineExtra P words) (lineExtraMat P words) hG).openedMonoidal₂
      UnitCharacter (Kc.extensionOfPassing (LineExtra P words) (lineExtraMat P words) hG).openedDagger₂)
  (D₁ : LetterDuals (liftAlph L P.hdiag P.frt)) (hK : Kin.code = codePK P.atoms)

section Strand

/-- **The identification of the strand ranges into the palette with the extras.** -/
abbrev stateStrandIn :=
  (projectionIncl (component₂Dagger (stateDatum P words Kc hG char))).map
    ((toComponent₂ (stateDatum P words Kc hG char)).map
      ((Extension.ι₂ (stateDatum P words Kc hG char).ext).map (strandRangeIso (Φ := Φ) P words).inv))

/-- **The identification of the strand ranges out of the palette with the extras.** -/
abbrev stateStrandOut :=
  (projectionIncl (component₂Dagger (stateDatum P words Kc hG char))).map
    ((toComponent₂ (stateDatum P words Kc hG char)).map
      ((Extension.ι₂ (stateDatum P words Kc hG char).ext).map (strandRangeIso (Φ := Φ) P words).hom))

/-- The strand outclusion followed by the inclusion is the identity. -/
theorem stateStrandOut_comp_in :
    stateStrandOut P words Kc hG char ≫ stateStrandIn P words Kc hG char = 𝟙 _ := by
  exact ((Extension.ι₂ (stateDatum P words Kc hG char).ext ⋙ toComponent₂ (stateDatum P words Kc hG char) ⋙
    projectionIncl (component₂Dagger (stateDatum P words Kc hG char))).mapIso
      (strandRangeIso (Φ := Φ) P words)).hom_inv_id

/-- The strand inclusion followed by the outclusion is the identity. -/
theorem stateStrandIn_comp_out :
    stateStrandIn P words Kc hG char ≫ stateStrandOut P words Kc hG char = 𝟙 _ := by
  exact ((Extension.ι₂ (stateDatum P words Kc hG char).ext ⋙ toComponent₂ (stateDatum P words Kc hG char) ⋙
    projectionIncl (component₂Dagger (stateDatum P words Kc hG char))).mapIso
      (strandRangeIso (Φ := Φ) P words)).inv_hom_id

/-- The adjoint of the identification of the strand ranges in is the identification out. -/
theorem stateStrandIn_adjoint :
    (paletteDagger₂ (stateDatum P words Kc hG char)).adjoint (stateStrandIn P words Kc hG char) =
      stateStrandOut P words Kc hG char := by
  have h : (extRangeDagger (lineExtAlph P words)).adjoint (strandRangeIso (Φ := Φ) P words).inv =
      (strandRangeIso (Φ := Φ) P words).hom := by
    rw [← strandRangeIso_unitary, (extRangeDagger (lineExtAlph P words)).adjoint_adjoint]
  exact (projectionIncl_map_adjoint _ _).symm.trans
    (congrArg (projectionIncl (component₂Dagger (stateDatum P words Kc hG char))).map
      ((toComponent₂_map_adjoint (stateDatum P words Kc hG char) _).symm.trans
        (congrArg (toComponent₂ (stateDatum P words Kc hG char)).map
          ((Extension.ι₂_adjoint (stateDatum P words Kc hG char).ext _).trans
            (congrArg (Extension.ι₂ (stateDatum P words Kc hG char).ext).map h)))))

end Strand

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

variable [RigidCategory (UnitPalette (stateDatum P words Kc hG char))]
  [IsIdempotentComplete (UnitPalette (stateDatum P words Kc hG char))]
  (G : Kc.OpenedGrades (stateDatum P words Kc hG char))
  {T' : G.paletteGrades.toStructuralGrading.Balanced}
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

local notation "κ" => (Word.letter (none : PLetter L.period))

/-- **The included grade projector of a grade, through the identity corner of the strand.** -/
abbrev stateGradeConj (g : G.Γ) :=
  (paletteStrandIso P words Kc hG char).inv ≫
    (paletteInclusion (stateDatum P words Kc hG char)).map
      ((G.paletteGrades.projection g).app (paletteStrand (stateDatum P words Kc hG char))) ≫
    (paletteStrandIso P words Kc hG char).hom

/-- The conjugated grade projectors are orthogonal idempotents. -/
theorem stateGradeConj_mul (g h : G.Γ) :
    stateGradeConj P words Kc hG char G g ≫ stateGradeConj P words Kc hG char G h =
      (paletteStrandIso P words Kc hG char).inv ≫
        (paletteInclusion (stateDatum P words Kc hG char)).map
          ((G.paletteGrades.projection g).app (paletteStrand (stateDatum P words Kc hG char)) ≫
            (G.paletteGrades.projection h).app (paletteStrand (stateDatum P words Kc hG char))) ≫
        (paletteStrandIso P words Kc hG char).hom := by
  rw [conj_comp_conj _ _ (paletteStrandIso P words Kc hG char).hom_inv_id, Functor.map_comp]

/-- The conjugated grade projectors are idempotent. -/
theorem stateGradeConj_idem (g : G.Γ) :
    stateGradeConj P words Kc hG char G g ≫ stateGradeConj P words Kc hG char G g =
      stateGradeConj P words Kc hG char G g := by
  rw [stateGradeConj_mul, G.paletteGrades.idempotent]

/-- The conjugated grade projectors of distinct grades are orthogonal. -/
theorem stateGradeConj_orth {g h : G.Γ} (hgh : g ≠ h) :
    stateGradeConj P words Kc hG char G g ≫ stateGradeConj P words Kc hG char G h = 0 := by
  rw [stateGradeConj_mul, G.paletteGrades.orthogonal _ hgh, Functor.map_zero, Limits.zero_comp,
    Limits.comp_zero]

/-- The conjugated grade projectors are self-adjoint: they are the included grade projectors of the component,
central idempotents. -/
theorem stateGradeConj_adj (g : G.Γ) :
    (paletteDagger₂ (stateDatum P words Kc hG char)).adjoint (stateGradeConj P words Kc hG char G g) =
      stateGradeConj P words Kc hG char G g := by
  rw [stateGradeConj, ← paletteInclusion_grade P words Kc hG char G g, ← projectionIncl_map_adjoint,
    ← toExtComponent_adjoint]
  exact congrArg (fun x => (projectionIncl (component₂Dagger (stateDatum P words Kc hG char))).map
    ((toExtComponent (stateDatum P words Kc hG char)).map x))
      (G.grade_adjoint (componentRows (stateDatum P words Kc hG char)) g _)

/-- The square root of the rank of a grade block is nonzero. -/
theorem sqrt_gradeD_ne_zero : (((Real.sqrt G.d : ℝ) : ℂ)) ≠ 0 := by
  have : (0 : ℝ) < Real.sqrt G.d := Real.sqrt_pos.mpr (by exact_mod_cast G.d_pos)
  exact_mod_cast this.ne'

/-- **The pin of the grade reader of the strand at an opened point, scaled by `√d`, is the conjugate of the included
grade projector of the grade of the point** by the identifications of the strand ranges. -/
theorem statePalette_pinA_conj (hr : Kin.reader = codeReader P.atoms) (hlabel : Function.Surjective G.label)
    (t : Fin (Fintype.card Kc.Point)) :
    (((Real.sqrt G.d : ℝ) : ℂ)) • statePinA P words (statePaletteReading P words Kc hG char D₁)
        (statePalettePoints P words Kc hG char D₁ hK) t =
      stateStrandIn P words Kc hG char ≫
        stateGradeConj P words Kc hG char G (tagGrade P words Kc hG char G hlabel t) ≫
        stateStrandOut P words Kc hG char := by
  rw [statePinA, statePalette_pin_grade P words Kc hG char D₁ hK G hr (tagGrade P words Kc hG char G hlabel t) t
    (tagGrade_label P words Kc hG char G hlabel t)]
  exact smul_conj_inv_smul _ (sqrt_gradeD_ne_zero P words Kc hG char G) _ _

/-- **The scaled pins of the grade reader are idempotent.** -/
theorem statePalette_pinA_idem (hr : Kin.reader = codeReader P.atoms) (hlabel : Function.Surjective G.label)
    (t : Fin (Fintype.card Kc.Point)) :
    ((((Real.sqrt G.d : ℝ) : ℂ)) • statePinA P words (statePaletteReading P words Kc hG char D₁)
        (statePalettePoints P words Kc hG char D₁ hK) t) ≫
      ((((Real.sqrt G.d : ℝ) : ℂ)) • statePinA P words (statePaletteReading P words Kc hG char D₁)
        (statePalettePoints P words Kc hG char D₁ hK) t) =
      (((Real.sqrt G.d : ℝ) : ℂ)) • statePinA P words (statePaletteReading P words Kc hG char D₁)
        (statePalettePoints P words Kc hG char D₁ hK) t := by
  rw [statePalette_pinA_conj P words Kc hG char D₁ hK G hr hlabel t]
  exact (conj_comp_conj _ _ (stateStrandOut_comp_in P words Kc hG char) _ _).trans
    (congrArg (fun x => stateStrandIn P words Kc hG char ≫ x ≫ stateStrandOut P words Kc hG char)
      (stateGradeConj_idem P words Kc hG char G _))

/-- **The scaled pins of the grade reader at distinct points are orthogonal.** -/
theorem statePalette_pinA_orth (hr : Kin.reader = codeReader P.atoms) (hlabel : Function.Surjective G.label)
    (t s : Fin (Fintype.card Kc.Point)) (hts : t ≠ s) :
    ((((Real.sqrt G.d : ℝ) : ℂ)) • statePinA P words (statePaletteReading P words Kc hG char D₁)
        (statePalettePoints P words Kc hG char D₁ hK) t) ≫
      ((((Real.sqrt G.d : ℝ) : ℂ)) • statePinA P words (statePaletteReading P words Kc hG char D₁)
        (statePalettePoints P words Kc hG char D₁ hK) s) = 0 := by
  rw [statePalette_pinA_conj P words Kc hG char D₁ hK G hr hlabel t,
    statePalette_pinA_conj P words Kc hG char D₁ hK G hr hlabel s]
  exact (conj_comp_conj _ _ (stateStrandOut_comp_in P words Kc hG char) _ _).trans
    ((congrArg (fun x => stateStrandIn P words Kc hG char ≫ x ≫ stateStrandOut P words Kc hG char)
      (stateGradeConj_orth P words Kc hG char G
        (fun e => hts ((tagGrade_bijective P words Kc hG char G hlabel).1 e)))).trans
      ((congrArg (stateStrandIn P words Kc hG char ≫ ·) Limits.zero_comp).trans Limits.comp_zero))

/-- **The scaled pins of the grade reader are self-adjoint.** -/
theorem statePalette_pinA_adj (hr : Kin.reader = codeReader P.atoms) (hlabel : Function.Surjective G.label)
    (t : Fin (Fintype.card Kc.Point)) :
    (paletteDagger₂ (stateDatum P words Kc hG char)).adjoint ((((Real.sqrt G.d : ℝ) : ℂ)) •
      statePinA P words (statePaletteReading P words Kc hG char D₁) (statePalettePoints P words Kc hG char D₁ hK) t) =
      (((Real.sqrt G.d : ℝ) : ℂ)) • statePinA P words (statePaletteReading P words Kc hG char D₁)
        (statePalettePoints P words Kc hG char D₁ hK) t := by
  rw [statePalette_pinA_conj P words Kc hG char D₁ hK G hr hlabel t]
  exact adjoint_conj (paletteDagger₂ (stateDatum P words Kc hG char)).toComplexDagger _ _
    (stateStrandIn_adjoint P words Kc hG char) _ (stateGradeConj_adj P words Kc hG char G _)

/-- The grade projectors at the grades of the opened points add up to the identity. -/
theorem sum_tagGrade_projection (hlabel : Function.Surjective G.label)
    (V : UnitPalette (stateDatum P words Kc hG char)) :
    ∑ t, (G.paletteGrades.projection (tagGrade P words Kc hG char G hlabel t)).app V = 𝟙 V :=
  ((tagGrade_bijective P words Kc hG char G hlabel).sum_comp
    (fun g => (G.paletteGrades.projection g).app V)).trans (G.paletteGrades.total V)

/-- **The scaled pins of the grade reader add up to the identity**: they are the conjugates of the included grade
projectors of the grades of the points, which add up to the identity. -/
theorem statePalette_pinA_total (hr : Kin.reader = codeReader P.atoms) (hlabel : Function.Surjective G.label) :
    ∑ t, (((Real.sqrt G.d : ℝ) : ℂ)) • statePinA P words (statePaletteReading P words Kc hG char D₁)
        (statePalettePoints P words Kc hG char D₁ hK) t = 𝟙 _ :=
  (Finset.sum_congr rfl fun t _ => statePalette_pinA_conj P words Kc hG char D₁ hK G hr hlabel t).trans
    (sum_conj_of_total _ _ (stateStrandIn_comp_out P words Kc hG char) _
      (sum_conj_map_of_total _ _ _ (sum_tagGrade_projection P words Kc hG char G hlabel _)))

/-- **The grades act on the roster by the roster shifts of their labels**, in the plain case. -/
@[instance_reducible]
def stateCutAction (hS : StructuralPointedPalette Ssym)
    (plain : ∀ a : InvertibleLabel (Karoubi (Opened (centralImage (G.paletteGrades.evenCenter T')) Ssym.fib)),
      (GradeProjectors.toStructuralGrading (GradeProjectors.karoubi (GradeProjectors.opened
        (GradeProjectors.evenCenter G.paletteGrades T') Ssym.fib G.paletteGrades
        (GradeProjectors.evenCenter_neutral G.paletteGrades T')))).labelGrade
          (openedKaroubiUnit_scalarSimple (GradeProjectors.evenCenter G.paletteGrades T') Ssym.fib) a = 1 → a = 1)
    (squares : ∀ {X Y : (completedProjectionNorm N).Completed} (f : X ⟶ Y),
      ∃ g : X ⟶ X, f ≫ (completedProjectionNorm N).dagger.adjoint f =
        g ≫ (completedProjectionNorm N).dagger.adjoint g) :
    MulAction G.Γ (OrbitRoster S) :=
  rosterAction S squares (gradeLabelOf Ssym hS) (gradeLabelOf_mul Ssym hS plain)

end Link

end SymPlGH.Evaluation.Ordinary.Palette
