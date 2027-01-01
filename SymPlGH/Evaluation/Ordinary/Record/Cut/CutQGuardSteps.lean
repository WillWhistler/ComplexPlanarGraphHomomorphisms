module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQGaugeTags
public import SymPlGH.Evaluation.Ordinary.Record.Strands.GuardSteps
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The tags of the coordinates and the steps of the guarded roles at the cut, type Q

See Lemma 17.27.

In a coherent matrix-unit gauge of type Q of the inputs at the cut the coordinates carry their tags in the frames of
the gauge (`cut_tag_coords_q`, as `cut_tag_coords_m` for type M): the projectors of a typed `X` step the labels of the
coordinates in their supports by the tags since the components of its support control vanish off the steps
(`physPtX_supp`, `h_rq_xl`). So the projectors of the ports of every guarded role step the labels as its law prescribes,
on its input (`cut_hinQ`) and on its output (`cut_houtQ`).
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

/-- **The coordinates carry their tags in the frames of a coherent matrix-unit gauge of type Q at the cut**
(`gaugeTagCoords`): the projectors of a typed `X` step the labels by the tags (`physPtX_supp`, `h_rq_xl`). -/
theorem cut_tag_coords_q :
    TagCoords PRo I.tagTr cutTrXL
      (gaugeFr PRo I.tagTr I.lineR cutTrXL I.Pp GG PσL I.Tf I.grOf (· = cutL .even) (cutFam PRo PσL famA (cutDflt I))
        (multMUQ PRo PσL (cut_hmaq I hμ) I.hM rowA colA multA) I.tagIx enc HQ)
      (gaugeTup PRo I.Pp GG PσL (cutFam PRo PσL famA (cutDflt I)) (multMUQ PRo PσL (cut_hmaq I hμ) I.hM rowA colA multA)
        enc) PtQ :=
  gaugeTagCoords PRo I.tagTr I.lineR cutTrXL I.Pp GG PσL I.Tf I.grOf (· = cutL .even)
    (cutFam PRo PσL famA (cutDflt I)) (multMUQ PRo PσL (cut_hmaq I hμ) I.hM rowA colA multA) I.tagIx enc
    (physPtX T R (cutPalB I.toCutPalData) I.Pp GG I.C I.toCutPalData.RQl (RQl_rRealB I.toCutPalData) I.e) HQ
    (fun b v s hs => physPtX_supp T R (cutPalB I.toCutPalData) I.Pp GG I.C I.toCutPalData.RQl
      (RQl_rRealB I.toCutPalData) I.e I.tagTr (fun o v b c hc => I.h_rq_xl o v b c hc) b v s hs)

include hμ enc in
/-- **The projectors of the input ports of a guarded role at the cut step the labels as its law prescribes** (the
hypothesis `hin` of the fibre law of the configured family). -/
theorem cut_hinQ (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀))
    (hk : isGuardedRole k = true) (τ : Config I.D)
    (p : Path I.J₀ ((withReaders (physTables T R).signature).input (Fin.castAdd _ ((PRo).coupon k))))
    (i : WordIdx (pdim (I.Pp.gauge GG).fibre (someL PσL))
      ((withReaders (physTables T R).signature).input (Fin.castAdd _ ((PRo).coupon k))))
    (hfit : LabelsFit (I.Pp.gauge GG).fibre (someL PσL) _ p i)
    (hne : InSupp (posOp _ (inProj (physRoleOf T R) (I.Pp.gauge GG).fibre (someL PσL)
      (ptAt (I.Pp.gauge GG).fibre (someL PσL) PtQ (cfgList τ)) (ptAt (I.Pp.gauge GG).fibre (someL PσL) PtQ (cfgList τ))
      (Fin.castAdd _ ((PRo).coupon k), refs₀))) i) :
    StepsOK (roleCs I.lineR (tagSteps I.tagTr) (PRo).words k τ).1 (lab p) :=
  guard_hin PRo (physRoleOf T R) I.tagTr I.lineR PtQ PtQ (physRoles_roleOf_coupon T R) (HQ).lines
    (cut_tag_coords_q I R hμ hQ enc) (fun v s hs => (cut_tag_coords_q I R hμ hQ enc).shift _ v s (isSortT_even PRo) hs)
    k hk τ p i hfit hne

include hμ enc in
/-- **The projectors of the output ports of a guarded role at the cut step the labels as its law prescribes** (the
hypothesis `hout` of the fibre law of the configured family). -/
theorem cut_houtQ (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀))
    (hk : isGuardedRole k = true) (τ : Config I.D)
    (q : Path I.J₀ ((withReaders (physTables T R).signature).output (Fin.castAdd _ ((PRo).coupon k))))
    (o : WordIdx (pdim (I.Pp.gauge GG).fibre (someL PσL))
      ((withReaders (physTables T R).signature).output (Fin.castAdd _ ((PRo).coupon k))))
    (hfit : LabelsFit (I.Pp.gauge GG).fibre (someL PσL) _ q o)
    (hne : InSupp (posOp _ (outProj PRo (physRoleOf T R) (I.Pp.gauge GG).fibre (someL PσL)
      (ptAt (I.Pp.gauge GG).fibre (someL PσL) PtQ (cfgList τ)) (ptAt (I.Pp.gauge GG).fibre (someL PσL) PtQ (cfgList τ))
      (Fin.castAdd _ ((PRo).coupon k), refs₀))) o) :
    StepsOK (roleCs I.lineR (tagSteps I.tagTr) (PRo).words k τ).2 (lab q) :=
  guard_hout PRo (physRoleOf T R) I.tagTr I.lineR PtQ PtQ (physRoles_roleOf_coupon T R) (HQ).lines
    (cut_tag_coords_q I R hμ hQ enc) k hk τ q o hfit hne

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
