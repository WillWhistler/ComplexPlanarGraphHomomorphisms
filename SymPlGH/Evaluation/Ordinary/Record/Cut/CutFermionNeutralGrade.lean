module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionFieldsP
public import SymPlGH.Evaluation.Symmetric.FermionNeutralFibreFix
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The neutral fibre over the pairs lies in the unit grade of the tags of `A`

Lemmas 17.16, 17.19 and 17.27.
Over the pairs, the grade readers of the tags of `A` are the fibres of the grade factors of the tags
(`CutFieldsFP.tagGradeSum_eq_liftPair`). When the neutral fibre over the pairs has a frame of components of even and
odd points of the strand fixed by the grade factor of the unit grade, the reader of the unit grade fixes every vector
of the neutral fibre at every label (`CutFieldsFP.tagGradeSum_one_fix`), in particular the matrix-unit vectors of the
balanced units.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (statePalette PLetter RoleParity StateMatrixUnits GradeTagsA GradedMulR
  gradeOf unitReadA)
open PlanarCounting.Statement SymPlGH.GHStatement
open Matrix
open SymPlGH.Algebra.Super (gradingOp sgn)
open SymPlGH.Evaluation.Odd.Overlap.ShiftClock (algNum)
open scoped Matrix

universe u v

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {Q : Type} [Category.{0} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool)}
  {fo : DaggerKaroubi d.toComplexDagger} {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)}
  (Mv : FermionMove Pl fo ε)
  {Dp : ℕ} (O : OpenedPoints (DaggerKaroubi.monoidalDagger d) ((cutReadingB pd R).w (.letter none)) Dp)

open scoped Notation.Tu Notation.RgR_PpR Notation.CR Notation.RgF Notation.PpF_parF Notation.TfE Notation.TGS
  SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.αA

attribute [local instance] CutFieldsFP.gG CutFieldsFP.fG CutFieldsFP.dG CutFieldsFP.aG CutFieldsFP.nμ

/-- **The grade readers of the tags of `A` over the pairs are the fibres of the grade factors.** -/
theorem CutFieldsFP.tagGradeSum_eq_liftPair (F : CutFieldsFP pd R Mv O) (h : F.Gl) (a c : J₀) :
    TGS (cutL .even) h a c =
      (cutFermionFibre pd R Mv).liftPair
        ((cutReadingB pd R).fibreMor Pl (strandConj pd R (gradeOf F.gt F.tagTr₀ h))) a c := by
  refine (RegularFermionFibre.tagGradeSum_liftPair (cutFermionFibre pd R Mv) (cutTagFibT pd R Pl F.tA)
    (cutGrOfF F.gtag) (cutL .even) h a c).trans ?_
  congr 1
  funext l m
  unfold tagGradeSum
  rw [← F.hT2 h, ← strandConj_sum, GeneratedReading.fibreMor_sum]
  exact Finset.sum_congr rfl fun g _ => cutTagFibT_even pd R Pl F.tA g l m

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
