module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionUnitRQX
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionUnitTags
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The tags of the units of matrix-unit vectors at the cut

The blocks of type M (Lemmas 17.16, 17.19, 17.20 and 17.27). For matrix-unit vectors of the neutral
fibre over the pairs, the tags of the units come from the
block-unit states of the strand (`UnitTagsF.ofBlocks`): the grade readers of `A` commute with the units since the
reader of the unit grade fixes the vectors, combinations of the components of points of a frame fixed by the grade
factor of the unit grade (`liftPair_fibreMor_fix_of_span`, `cutVecUnits_hGRm_at`), and the components of the controlled
projectors commute with the units (`cutVecUnits_hRQm`). This is `UnitTagsF.ofVecUnits`.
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
open scoped Matrix
open SymPlGH.Algebra.Super (gradingOp)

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

open scoped Notation.RgF Notation.CR Notation.CF Notation.TfE Notation.TGS
  SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.αA Notation.RQX Notation.kX Notation.wN Notation.wX

attribute [local instance] CutFieldsFP.gG CutFieldsFP.fG CutFieldsFP.dG CutFieldsFP.aG CutFieldsFP.nμ

variable (Lc : LeftFermion Mv) {m m' : ℕ} (u : Fin m → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ wN))
  (w : Fin m' → (fo ⟶ wN))
  (hEL : ∀ o v i, (cutReadingB pd R).pointLMul (actLX pd o) (u i) ≫ kX[o, v] =
    kX[o, v] ≫ (cutReadingB pd R).pointLMul (actLX pd o) (u i))
  (hWL : ∀ o v j, (fo ◁ kX[o, v]) ≫ (w j ▷ wX[o]) ≫ ((cutReadingB pd R).e _ _).inv ≫
      (cutReadingB pd R).G (actLX pd o) =
    (w j ▷ wX[o]) ≫ ((cutReadingB pd R).e _ _).inv ≫ (cutReadingB pd R).G (actLX pd o) ≫ kX[o, v])
  (hER : ∀ o v i, (cutReadingB pd R).pointRMul (actRX pd o) (u i) ≫ kX[o, v] =
    kX[o, v] ≫ (cutReadingB pd R).pointRMul (actRX pd o) (u i))
  (hWR : ∀ o v j, (kX[o, v] ▷ fo) ≫ (wX[o] ◁ w j) ≫ ((cutReadingB pd R).e _ _).inv ≫
      (cutReadingB pd R).G (actRX pd o) =
    (wX[o] ◁ w j) ≫ ((cutReadingB pd R).e _ _).inv ≫ (cutReadingB pd R).G (actRX pd o) ≫ kX[o, v])

variable {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
variable {x : Blk → Fin B → Fin B → ∀ a : J₀, (RgF).Idx (.letter qStrandL) a a → ℂ}

include Lc hEL hWL hER hWR in
/-- **The tags of the units of matrix-unit vectors** (Lemma 17.16, matrix summands): from
the factorization of the tags of `A` through block-unit states, the links of the block units, vectors that are
combinations of the components of points fixed by the grade factor of the unit grade, the blocks of the points of a
typed `X`, and the commutation of the pinned controlled projectors of `X` with the multiplications by the points. -/
def UnitTagsF.ofVecUnits (F : CutFieldsFP pd R Mv O)
    (hx : RegularFibre.VecUnits ((RgF).mulFam (mulF pd)) ((RgF).cupVec (mulF pd) (unitF pd))
      ((RgF).unitVec (unitF pd)) x)
    (eB : Blk → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ R.w αA))
    (hl : ∀ k, F.mulIdx F.t₀ k = k) (hr : ∀ k, F.mulIdx k F.t₀ = k) (hz : ∀ i, eB i ≫ F.gt F.t₀ = eB i)
    (blkOf : cutGy F.nT (cutL .even) → Blk × Blk) (hιblk : ∀ g, blkOf (F.ιA _ g) = (blkOf g).swap)
    (hT4 : ∀ g, F.tA (cutGyA F.nT g) = gradeOf F.gt F.tagTr₀ (cutGrOfF F.gtag _ g) ≫
      lmulA _ _ R (eB (blkOf g).1) ≫ rmulA _ _ R (eB (blkOf g).2))
    (hlinkL : ∀ i (b c : J₀), ∑ p, cutUnitLF pd R Mv x (cutL .even) i p p b c =
      ∑ p : Fin 1, (cutFermionFibre pd R Mv).liftPair
        (cutUnitL pd R Pl (fun i (_ _ : Fin 1) => eB i) (cutL .even) i p p) b c)
    (hlinkR : ∀ i (b c : J₀), ∑ p, cutUnitRF pd R Mv x (cutL .even) i p p b c =
      ∑ p : Fin 1, (cutFermionFibre pd R Mv).liftPair
        (cutUnitR pd R Pl (fun i (_ _ : Fin 1) => eB i) (cutL .even) i p p) b c)
    (blkXv : Bool → Fin Dp → Blk × Blk)
    (hRQXblk : ∀ (o : Bool) (v : Fin Dp) (b c : J₀),
      codeCompOf CF RQX[o] b c v =
        (∑ p, cutUnitLF pd R Mv x (cutL (.odd o)) (blkXv o v).1 p p b c) *
          (∑ q, cutUnitRF pd R Mv x (cutL (.odd o)) (blkXv o v).2 q q b c) * codeCompOf CF RQX[o] b c v)
    {extra : Finset ℂ} (Rf : PhysRecordField P (physCover (PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀) extra))
    (hc : RoleParity (physRoleOf (PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀) Rf
      ((physRoles (PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀) Rf).coupon .copy)))
    (hw₁ : cutSigIn (PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀) Rf .copy =
      [(physRoles (PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀) Rf).letter .even])
    (hw₂ : cutSigOut (PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀) Rf .copy =
      [(physRoles (PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀) Rf).letter .even,
        (physRoles (PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀) Rf).letter .even])
    (hxs : ∀ i p q a, (cutReadingB pd R).PointSpan Mv Lc u w a (x i p q a))
    (hg : ∀ i, u i ≫ strandConj pd R (gradeOf F.gt F.tagTr₀ 1) = u i)
    (hq : ∀ j, w j ≫ strandConj pd R (gradeOf F.gt F.tagTr₀ 1) = w j) :
    UnitTagsF pd R Mv O (fun y g => (cutFermionFibre pd R Mv).liftPair (cutTagFibT pd R Pl F.tA y g))
      (cutGrOfF F.gtag) F.ιA (cutUnitLF pd R Mv x) (cutUnitRF pd R Mv x) :=
  have hGRm := cutVecUnits_hGRm_at pd R Mv O F x Rf hc hw₁ hw₂
    (fun i p q a => by
      rw [CutFieldsFP.tagGradeSum_eq_liftPair pd R Mv O F]
      exact (cutReadingB pd R).liftPair_fibreMor_fix_of_span Mv Lc u w _ hg hq a (x i p q a) (hxs i p q a))
  UnitTagsF.ofBlocks pd R Mv O F _ _ eB hl hr hz blkOf hιblk hT4 hlinkL hlinkR blkXv hRQXblk hGRm
    (cutVecUnits_hRQm pd R Mv O Lc u w hEL hWL hER hWR F x hxs (cutF_matrixUnitActsA pd R Mv hx) eB blkOf hT4
      hlinkL hlinkR hGRm)

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
