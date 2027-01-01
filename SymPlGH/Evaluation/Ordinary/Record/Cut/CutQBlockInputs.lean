module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQGaugeTags
public import SymPlGH.Evaluation.Ordinary.Record.PhysGaugeConds
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutAssemblyData
public import SymPlGH.Evaluation.Ordinary.Record.PhysBlockUnitsQ
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The reader of `A` and the units of the collected blocks at the type-Q cut

See Lemma 17.27.

At the cut the components of the reader of `A` are the families of its tags (`CutRecordCore.hRQA`), so in a coherent
matrix-unit gauge of type Q the Kronecker operator of the family of the reader of `A` at a tag is the projector of the
tag of the gauge (`cutQ_hRd`, from `physHRd_gauge` with the gauge data of the tags `cutGaugeTagsQ`): the hypothesis
`hRd` of the collected blocks at the cut, at the projectors of the tags `gaugePt` of the split data. The collected
blocks of the physical family carry the units of type Q of the gauge of their input `A` to those of their output `A`
(`cutQ_hFu`, from the unit law of the role Block of the inputs, `CutRecordCore.hmBlock`): the hypothesis `hFu`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity)
open PlanarCounting.Statement SymPlGH.GHStatement
open Matrix
open scoped Matrix

namespace Ribbon

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq
attribute [local instance] CutRecordCore.fJ CutRecordCore.dJ CutRecordCore.fGy CutRecordCore.dGy
attribute [local instance] CutRecordCore.gG CutRecordCore.fG CutRecordCore.dG CutRecordCore.aG
attribute [local instance] CutRecordCore.fBlk CutRecordCore.dBlk CutRecordCore.nB CutRecordCore.nD

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0}
  [NeZero Lf.period] {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀} (I : CutRecordCore T)
  {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

open scoped Notation.PRo Notation.PσL SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PL_q

variable {K₀ : ℕ}
  {V : ∀ (y : PLetter Lf.period) (l m : I.J₀), Matrix (I.Rg.Idx (.letter y) l m) (I.Rg.Idx (.letter y) l m) ℂ}
  {famA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → I.Gy (cutL .even)}
  {multA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → Fin 2}
  {rowA colA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → Fin I.B}
  {blkX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → I.Blk × I.Blk}
  {rowX colX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Fin I.B}
  {multX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Fin K₀}
  {liveX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Bool}
  {πX : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL (.odd true))) l m ≃ I.Rg.Idx (.letter (cutL (.odd false))) m l}
  {lA GrA : ∀ l m : I.J₀, Matrix (I.Rg.Idx (.letter (cutL .even)) l m) (I.Rg.Idx (.letter (cutL .even)) l m) ℂ}
  {lX rX GrX : ∀ (b : Bool) (l m : I.J₀), Matrix (I.Rg.Idx (.letter (cutL (.odd b))) l m)
    (I.Rg.Idx (.letter (cutL (.odd b))) l m) ℂ} {Mq : QMultCoords K₀}


open scoped Notation.GG_3 Notation.PΦ_3 Notation.RdF_3

/-- **The Kronecker operator of the family of the reader of `A` at a tag at the type-Q cut is the projector of the
tag of the gauge** (the hypothesis `hRd` of the collected blocks at the cut). -/
theorem cutQ_hRd (hμ : I.μ = 2)
    (hQ : CutGaugeQ PRo I.Pp PσL (cutLB T R) I.mL I.mR (I.Tf (cutL .even)) (I.ιA (cutL .even)) I.blkOf
      (fun b l m => I.readProjL R (.odd b) l m) V famA multA rowA colA blkX rowX colX multX liveX πX lA GrA lX rX GrX
      Mq)
    (ptX : ∀ x : Fin (physTables T R).letters, Fin I.D → Matrix (Fin (pdim PΦ PL x)) (Fin (pdim PΦ PL x)) ℂ)
    (z : List (Fin I.D)) (t₀ : ℕ) :
    readerKron PΦ PL ((PRo).letter .even)
        (readerFam PΦ PL (physFam T R (cutPalB I.toCutPalData) (gRZ T R I.toCutPalData.Z)
          (gRZ_rRealB I.toCutPalData T R) PΦ RdF z) ((PRo).letter .even) t₀) =
      gaugePt PRo I.Pp GG PσL (cutFam PRo PσL famA (cutDflt I)) I.tagIx ptX ((PRo).letter .even) (z.getD t₀ 0) :=
  physHRd_gauge T R (cutPalB I.toCutPalData) I.Pp GG (gRZ T R I.toCutPalData.Z) (gRZ_rRealB I.toCutPalData T R) RdF
    I.tagTr I.lineR cutTrXL I.Tf I.grOf (· = cutL .even) (cutFam PRo PσL famA (cutDflt I))
    (multMUQ PRo PσL (cut_hmaq I hμ) I.hM rowA colA multA) I.tagIx ptX (cutGaugeTagsQ I R hμ hQ)
    (fun x v b c hx hX => physRdF_gauge T R (cutPalB I.toCutPalData) I.Pp GG I.C I.RQ (RQ_rRealB I.toCutPalData) I.e
      I.Tf I.tagIx (fun x v b c hx hX => by
        rcases physSort_cases T R x hx with rfl | ⟨o, rfl⟩
        · exact I.hRQA v b c
        · exact absurd rfl (hX o)) x v b c hx hX) z t₀

/-- **The collected blocks of the physical family at the type-Q cut carry the units of type Q of the gauge of their
input `A` to those of their output `A`** (the hypothesis `hFu` of the collected blocks at the cut). -/
theorem cutQ_hFu
    (hQ : CutGaugeQ PRo I.Pp PσL (cutLB T R) I.mL I.mR (I.Tf (cutL .even)) (I.ιA (cutL .even)) I.blkOf
      (fun b l m => I.readProjL R (.odd b) l m) V famA multA rowA colA blkX rowX colX multX liveX πX lA GrA lX rX GrX
      Mq)
    (w : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀) (bo : Bool) (z : List (Fin I.D)) (l c : I.J₀) (i : I.Blk)
    (r s : Fin I.B) :
    shapeAt PΦ PL (CutGaugeQ.unitQ (σ' := PσL) (ML := I.mL) (MR := I.mR) GG bo i r s)
        ((withReaders (physTables T R).signature).output
          (Fin.castAdd (physTables T R).letters ((PRo).coupon (.block w))))
        ((PRo).words w).length l c *
      physFam T R (cutPalB I.toCutPalData) (gRZ T R I.toCutPalData.Z) (gRZ_rRealB I.toCutPalData T R) PΦ RdF z
        (Fin.castAdd (physTables T R).letters ((PRo).coupon (.block w)), refs₀) l c =
    physFam T R (cutPalB I.toCutPalData) (gRZ T R I.toCutPalData.Z) (gRZ_rRealB I.toCutPalData T R) PΦ RdF z
        (Fin.castAdd (physTables T R).letters ((PRo).coupon (.block w)), refs₀) l c *
      shapeAt PΦ PL (CutGaugeQ.unitQ (σ' := PσL) (ML := I.mL) (MR := I.mR) GG bo i r s)
        ((withReaders (physTables T R).signature).input
          (Fin.castAdd (physTables T R).letters ((PRo).coupon (.block w))))
        0 l c :=
  physFam_block_unitQ T R (cutPalB I.toCutPalData) I.Pp GG (gRZ T R I.toCutPalData.Z) (gRZ_rRealB I.toCutPalData T R)
    (rReal_zero_cutPalB I.toCutPalData) RdF I.mL I.mR (fun bw h a c i p q => I.hmBlock R bw h i p q a c)
    w bo z l c i r s

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
