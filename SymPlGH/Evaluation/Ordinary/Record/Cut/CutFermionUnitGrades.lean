module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionUnitTags
public import SymPlGH.Evaluation.Ordinary.Record.Strands.GenMulGradeComm
public import SymPlGH.Evaluation.Ordinary.Record.Q.QCutBridges
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The grade readers of `A` commute with the units of matrix-unit vectors of the unit grade

Lemmas 17.19 and 17.27. On the fibre
over the pairs at the cut, the units of matrix-unit vectors of the neutral fibre are the left and right
multiplications by the vectors through the product of the strand. When the vectors are of the unit grade and the
product is the generated product of a record field, whose copy adds the grades of its outputs, the grade readers of
`A` commute with the units (`cutVecUnits_hGRm`): the field `hGRm` of the tags of the units.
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
  gradeOf unitReadA lmulA rmulA)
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
  Notation.CF SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.αA

attribute [local instance] CutFieldsFP.gG CutFieldsFP.fG CutFieldsFP.dG CutFieldsFP.aG CutFieldsFP.nμ
attribute [local instance] CutFieldsF.gG CutFieldsF.fG CutFieldsF.dG CutFieldsF.aG CutFieldsF.fGy CutFieldsF.dGy

/-- **The grade readers of `A` commute with the units of matrix-unit vectors of the unit grade**
Lemmas 17.19 and 17.27: when the product of the strand at the cut is the generated product of a
record field whose copy adds the
grades of its outputs on the fibre over the pairs. -/
theorem cutVecUnits_hGRm (F : CutFieldsFP pd R Mv O) {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
    (x : Blk → Fin B → Fin B → ∀ a : J₀, (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ)
    {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra))
    (hc : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .copy)))
    (hw₁ : cutSigIn Tu Rf .copy = [(physRoles Tu Rf).letter .even])
    (hw₂ : cutSigOut Tu Rf .copy = [(physRoles Tu Rf).letter .even, (physRoles Tu Rf).letter .even])
    (hm : mulF pd = cutMulG pd Tu Rf hc hw₁ hw₂)
    (hherm : ∀ (h : F.Gl) (y : PLetter Lf.period) (a b : J₀), (TGS y h a b)ᴴ =
      TGS y h a b)
    (hsum : ∀ (y : PLetter Lf.period) (a b : J₀), ∑ h, TGS y h a b = 1)
    (hcopy : ∀ (g g₁ g₂ : F.Gl) (a c : J₀), g ≠ g₂ * g₁ →
      cutGrade Tu Rf (cutPlainF pd R Mv) TfE (cutGrOfF F.gtag) g₁ (cutSigOut Tu Rf .copy) 0 a c *
        cutGrade Tu Rf (cutPlainF pd R Mv) TfE (cutGrOfF F.gtag) g₂ (cutSigOut Tu Rf .copy) 1 a c *
          cutRoleF Tu Rf (cutPlainF pd R Mv) .copy hc a c *
            cutGrade Tu Rf (cutPlainF pd R Mv) TfE (cutGrOfF F.gtag) g (cutSigIn Tu Rf .copy) 0 a c = 0)
    (hxN : ∀ i p q a, TGS (cutL .even) 1 a a *ᵥ x i p q a = x i p q a) :
    ∀ (g : F.Gl) i p q (b c : J₀),
      TGS (cutL .even) g b c * cutUnitLF pd R Mv x (cutL .even) i p q b c =
          cutUnitLF pd R Mv x (cutL .even) i p q b c * TGS (cutL .even) g b c ∧
        TGS (cutL .even) g b c * cutUnitRF pd R Mv x (cutL .even) i p q b c =
          cutUnitRF pd R Mv x (cutL .even) i p q b c * TGS (cutL .even) g b c := by
  intro g i p q b c
  rw [cutUnitLF_even, cutUnitRF_even, RegularFibre.vecL_mulFam, RegularFibre.vecR_mulFam, hm]
  exact ⟨leftMulMat_genMul_grade_comm (cutPlainF pd R Mv) (someL (physLetterT Tu Rf))
      ((physRoles Tu Rf).letter .even) _ _ hw₁ hw₂ _
      (fun h y a b => TGS (someL (physLetterT Tu Rf) y) h a b)
      (fun h y a b => hherm h _ a b) (fun y a b => hsum _ a b) hcopy g (x i p q b) (hxN i p q b) c,
    rightMulMat_genMul_grade_comm_of (cutPlainF pd R Mv) (someL (physLetterT Tu Rf))
      ((physRoles Tu Rf).letter .even) _ _ hw₁ hw₂ _
      (fun h y a b => TGS (someL (physLetterT Tu Rf) y) h a b)
      (fun h y a b => hherm h _ a b) (fun y a b => hsum _ a b) hcopy g (x i p q c) (hxN i p q c) b⟩

/-- The grade readers of the tags over the pairs are self-adjoint. -/
theorem CutFieldsFP.tagGradeSum_conjTranspose (F : CutFieldsFP pd R Mv O) (h : F.Gl) (y : PLetter Lf.period)
    (a b : J₀) : (TGS y h a b)ᴴ = TGS y h a b := by
  unfold tagGradeSum
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun g _ => (pair_tag_families (cutFermionFibre pd R Mv) F.fields.Tf F.fields.M
    F.fields.grOf (· = cutL .even) F.fields.hTadj F.fields.hTidem F.fields.hTorth F.fields.hTsum F.fields.hTrank
    F.fields.hTshift).adjoint y g a b

/-- The grade readers of the tags over the pairs add up to the identity. -/
theorem CutFieldsFP.sum_tagGradeSum (F : CutFieldsFP pd R Mv O) (y : PLetter Lf.period) (a b : J₀) :
    ∑ h, TGS y h a b = 1 := by
  unfold tagGradeSum
  rw [Finset.sum_fiberwise Finset.univ (cutGrOfF F.gtag y) (fun g => TfE y g a b)]
  exact (pair_tag_families (cutFermionFibre pd R Mv) F.fields.Tf F.fields.M F.fields.grOf (· = cutL .even)
    F.fields.hTadj F.fields.hTidem F.fields.hTorth F.fields.hTsum F.fields.hTrank F.fields.hTshift).sum y a b

/-- **The copy adds the grades of its outputs on the fibre over the pairs**, from the grade law on the regular
fibre. -/
theorem CutFieldsFP.hGRcopy_pair (F : CutFieldsFP pd R Mv O) {extra : Finset ℂ}
    (Rf : PhysRecordField P (physCover Tu extra)) (hc : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .copy)))
    (g g₁ g₂ : F.Gl) (a c : J₀) (hne : g ≠ g₂ * g₁) :
    cutGrade Tu Rf (cutPlainF pd R Mv) TfE (cutGrOfF F.gtag) g₁ (cutSigOut Tu Rf .copy) 0 a c *
      cutGrade Tu Rf (cutPlainF pd R Mv) TfE (cutGrOfF F.gtag) g₂ (cutSigOut Tu Rf .copy) 1 a c *
        cutRoleF Tu Rf (cutPlainF pd R Mv) .copy hc a c *
          cutGrade Tu Rf (cutPlainF pd R Mv) TfE (cutGrOfF F.gtag) g (cutSigIn Tu Rf .copy) 0 a c = 0 := by
  rw [cutGradeF_eq pd R Mv Rf (cutTagFibT pd R Pl F.tA) (cutTagFibT_moveEquivariant pd R Mv F.tA),
    cutGradeF_eq pd R Mv Rf (cutTagFibT pd R Pl F.tA) (cutTagFibT_moveEquivariant pd R Mv F.tA),
    cutGradeF_eq pd R Mv Rf (cutTagFibT pd R Pl F.tA) (cutTagFibT_moveEquivariant pd R Mv F.tA),
    cutRoleF_pair pd R Mv Rf]
  exact (cutFermionFibre pd R Mv).liftPair_mul₄_zero (fun a c => F.fields.hGRcopyR Rf hc g g₁ g₂ a c hne) a c

/-- **The grade readers of `A` commute with the units of matrix-unit vectors of the unit grade**, at a record field
whose generated product is the product of the strand. -/
theorem cutVecUnits_hGRm_of (F : CutFieldsFP pd R Mv O) {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
    (x : Blk → Fin B → Fin B → ∀ a : J₀, (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ)
    {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra))
    (hc : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .copy)))
    (hw₁ : cutSigIn Tu Rf .copy = [(physRoles Tu Rf).letter .even])
    (hw₂ : cutSigOut Tu Rf .copy = [(physRoles Tu Rf).letter .even, (physRoles Tu Rf).letter .even])
    (hm : mulF pd = cutMulG pd Tu Rf hc hw₁ hw₂)
    (hxN : ∀ i p q a, TGS (cutL .even) 1 a a *ᵥ x i p q a = x i p q a) :
    ∀ (g : F.Gl) i p q (b c : J₀),
      TGS (cutL .even) g b c * cutUnitLF pd R Mv x (cutL .even) i p q b c =
          cutUnitLF pd R Mv x (cutL .even) i p q b c * TGS (cutL .even) g b c ∧
        TGS (cutL .even) g b c * cutUnitRF pd R Mv x (cutL .even) i p q b c =
          cutUnitRF pd R Mv x (cutL .even) i p q b c * TGS (cutL .even) g b c :=
  cutVecUnits_hGRm pd R Mv O F x Rf hc hw₁ hw₂ hm (CutFieldsFP.tagGradeSum_conjTranspose pd R Mv O F)
    (CutFieldsFP.sum_tagGradeSum pd R Mv O F)
    (fun g g₁ g₂ a c hne => CutFieldsFP.hGRcopy_pair pd R Mv O F Rf hc g g₁ g₂ a c hne) hxN

/-- **The grade readers of `A` commute with the units of matrix-unit vectors of the unit grade**, the product of the
strand being the generated product of the copy of any record field (`mulF_eq_gRZ`). -/
theorem cutVecUnits_hGRm_at (F : CutFieldsFP pd R Mv O) {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
    (x : Blk → Fin B → Fin B → ∀ a : J₀, (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ)
    {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra))
    (hc : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .copy)))
    (hw₁ : cutSigIn Tu Rf .copy = [(physRoles Tu Rf).letter .even])
    (hw₂ : cutSigOut Tu Rf .copy = [(physRoles Tu Rf).letter .even, (physRoles Tu Rf).letter .even])
    (hxN : ∀ i p q a, TGS (cutL .even) 1 a a *ᵥ x i p q a = x i p q a) :
    ∀ (g : F.Gl) i p q (b c : J₀),
      TGS (cutL .even) g b c * cutUnitLF pd R Mv x (cutL .even) i p q b c =
          cutUnitLF pd R Mv x (cutL .even) i p q b c * TGS (cutL .even) g b c ∧
        TGS (cutL .even) g b c * cutUnitRF pd R Mv x (cutL .even) i p q b c =
          cutUnitRF pd R Mv x (cutL .even) i p q b c * TGS (cutL .even) g b c :=
  cutVecUnits_hGRm_of pd R Mv O F x Rf hc hw₁ hw₂ (mulF_eq_gRZ pd R Tu Rf hc hw₁ hw₂) hxN

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
