module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQGuardSteps
public import SymPlGH.Evaluation.Ordinary.Record.Strands.PlainHio
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The steps of the nonzero entries of the plain roles at the cut, type Q

See Lemma 17.27.

In a coherent matrix-unit gauge of type Q of the inputs at the cut the family of a collected block commutes with the
reader projectors of the tags at its sort ports (`phys_blk_f`, the law of the controlled projectors at the collected
blocks `physLegLaw_blockB`), and the projectors of `A` step the labels by the tags (`cut_tag_coords_q`), so the nonzero
entries of every plain role step their label paths as its law prescribes (`cut_hioQ`).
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

open scoped Notation.PRo Notation.PσL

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
  (hμ : I.μ = 2)
  (hQ : CutGaugeQ PRo I.Pp PσL (cutLB T R) I.mL I.mR (I.Tf (cutL .even)) (I.ιA (cutL .even)) I.blkOf
    (fun b l m => I.readProjL R (.odd b) l m) V famA multA rowA colA blkX rowX colX multX liveX πX lA GrA lX rX GrX
    Mq)
  {n : ℕ} [NeZero n]
  (enc : ∀ x : Fin (physTables T R).letters, I.J₀ × I.J₀ × I.Gy (someL PσL x) × Fin (I.M (someL PσL x)) ↪ Fin n)

open scoped Notation.GG_3 Notation.HQ_PtQ

variable (rdF : ∀ x : Fin (physTables T R).letters, Fin I.D → ∀ b c : I.J₀,
  Matrix ((I.Pp.gauge GG).fibre.Idx (.letter (someL PσL x)) b c)
    ((I.Pp.gauge GG).fibre.Idx (.letter (someL PσL x)) b c) ℂ)

include hμ enc in
/-- **The nonzero entries of the plain roles at the cut step their label paths as their laws prescribe** (the
hypothesis `hio` of the fibre law of the configured family), for the fibre family of the atoms with any reader
families. -/
theorem cut_hioQ (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)) (hk : isPlain k = true)
    (τ : Config I.D) (l c : I.J₀)
    (p : Path I.J₀ ((withReaders (physTables T R).signature).input (Fin.castAdd _ ((PRo).coupon k))))
    (q : Path I.J₀ ((withReaders (physTables T R).signature).output (Fin.castAdd _ ((PRo).coupon k))))
    (o : WordIdx (pdim (I.Pp.gauge GG).fibre (someL PσL))
      ((withReaders (physTables T R).signature).output (Fin.castAdd _ ((PRo).coupon k))))
    (i : WordIdx (pdim (I.Pp.gauge GG).fibre (someL PσL))
      ((withReaders (physTables T R).signature).input (Fin.castAdd _ ((PRo).coupon k))))
    (hne : couponBlk PRo (physRoleOf T R) (I.Pp.gauge GG).fibre PσL PtQ PtQ
      (fun z => physFam T R (cutPalB I.toCutPalData) (gRZ T R I.Z) (gRZ_rRealB I.toCutPalData T R)
        (I.Pp.gauge GG).fibre rdF z) ((PRo).coupon k) (cfgList τ) l c o i ≠ 0)
    (hp0 : p 0 = l) (hpl : p (Fin.last _) = c) (hq0 : q 0 = l) (hql : q (Fin.last _) = c)
    (ho : LabelsFit (I.Pp.gauge GG).fibre (someL PσL) _ q o) (hi : LabelsFit (I.Pp.gauge GG).fibre (someL PσL) _ p i) :
    StepsOK (roleCsP I.lineR (tagSteps I.tagTr) (PRo).words k τ).1 (lab p) ∧
      StepsOK (roleCsP I.lineR (tagSteps I.tagTr) (PRo).words k τ).2 (lab q) := by
  have hcomm : ∀ (z : List (Fin I.D)) (w : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀),
      FamComm PRo (I.Pp.gauge GG).fibre (someL PσL) (ptAt (I.Pp.gauge GG).fibre (someL PσL) PtQ z)
        (physFam T R (cutPalB I.toCutPalData) (gRZ T R I.Z) (gRZ_rRealB I.toCutPalData T R)
          (I.Pp.gauge GG).fibre rdF z) (.block w) := fun z w => by
    have h := phys_blk_f T R (cutPalB I.toCutPalData) (I.Pp.gauge GG).fibre (CodeFibre.gauge I.Pp GG I.C)
      (cutOpsB I.toCutPalData) I.toCutPalData.RQl (RQl_rRealB I.toCutPalData) I.e (gRZ T R I.Z)
      (gRZ_rRealB I.toCutPalData T R) rdF I.hO.gauge (rReal_zero_cutPalB (pd := I.toCutPalData))
      (physLegLaw_blockB I.toCutPalData T R) z.get w
    rw [cutPhysPjQ I R hμ hQ z.get, List.ofFn_get] at h
    exact h
  exact plain_hio PRo (physRoleOf T R) I.tagTr I.lineR (I.Pp.gauge GG).fibre PσL PtQ PtQ
    (fun z => physFam T R (cutPalB I.toCutPalData) (gRZ T R I.Z) (gRZ_rRealB I.toCutPalData T R)
      (I.Pp.gauge GG).fibre rdF z) (physRoles_roleOf_coupon T R)
    (fun z z' c r r' => physFam_coupon_free T R (cutPalB I.toCutPalData) (I.Pp.gauge GG).fibre (gRZ T R I.Z)
      (gRZ_rRealB I.toCutPalData T R) rdF z z' c r r')
    hcomm (HQ).lines (fun v s hs => (cut_tag_coords_q I R hμ hQ enc).shift _ v s (isSortT_even PRo) hs)
    k hk τ l c p q o i hne hp0 hpl hq0 hql ho hi

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
