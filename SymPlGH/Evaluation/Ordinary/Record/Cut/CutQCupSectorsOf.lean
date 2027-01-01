module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQTablesOver
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQSecSupp
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQCoordsSecA
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QEpsCutOutLabs
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The sectors of the cups with the support of the comparisons at every split

See Lemmas 17.27 and 17.26.

At split data at the cut the cups read the sector of their letter leg off its resolved label reference: the sector
`gaugeSgA` of its tag at its labels, zero at a code (`rdOf`, `cutQεCup`). The sector vectors `cutQεC` put this sector
on every output `A` of a role at the label path of the law, the bit of `A` at a collected block being zero (`hublk`),
and on the output of a reader (`tOε_εCut_role`, `tOε_εCut_reader`); the frames read the sector `qSecA` of `A` off
the strand coordinates (`cutQCoordsOf_εS_frame`). So the states of the rotations of every comparison are supported
on the sectors read off the cups (`cutQ_hES`): the sectors of the cups with the support of the comparisons exist at
every split (`cutQCupSectorsOf`, `cut_q_cup_sectors_exist`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry LabelProp Strand CodeLegs
open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Record
open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity)
open SymPlGH.Algebra.Super (gradingOp)
open Matrix
open scoped Matrix Kronecker BigOperators

namespace Ribbon

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq
attribute [local instance] CutRecordCore.fJ CutRecordCore.dJ CutRecordCore.fGy CutRecordCore.dGy
attribute [local instance] CutRecordCore.gG CutRecordCore.fG CutRecordCore.dG CutRecordCore.aG
attribute [local instance] CutRecordCore.fBlk CutRecordCore.dBlk CutRecordCore.nB CutRecordCore.nD
attribute [local instance] CutQCoords.dec CutQCoords.grp CutQCoords.deq CutQCoords.nz

section Over

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀} (I : CutRecordInputs T) (hμ : I.μ = 2)
  {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (G : CutQGauge I hμ R)

open scoped Notation.PRo Notation.PσL SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PL_q Notation.PSig_2
  Notation.BF Notation.HQ Notation.GG Notation.PΦ_2 Notation.HS Notation.PEx_2 Notation.PGr_2

variable {I hμ R G} (d : CutQSplitDataG I hμ R G)

open scoped Notation.CC Notation.QSQ Notation.QSA Notation.RdF Notation.FamR Notation.QBfG_2 Notation.IdxC


set_option hygiene false in
local notation "SAd" => fun (v : Fin I.D) (l : I.J₀) => gaugeSgA (physRoles T R) I.Pp (physLetterT T R) (cutLB T R) G.V
  G.famA l ((tagSteps I.tagTr v : Equiv.Perm I.J₀) • l) (d.tg v)

set_option maxHeartbeats 3000000 in
open Classical in
/-- **The sectors of the cups with the support of the comparisons at split data** (`CutQCupSectorsAt`): the cups read
the sector of their letter leg off its resolved label reference (`cutQεCup` at `rdOf` of the sectors `gaugeSgA` of the
tags), and the states of the rotations of every comparison are supported on these sectors (`cutQ_hES`). -/
def cutQCupSectorsOf : CutQCupSectorsAt d where
  εCup := cutQεCup T R I.tagTr I.lineR (rdOf PRo (SAd))
  hES := cutQ_hES (T := T) (R := R) (F := BF) (Pp := I.Pp) (gg := GG) (C₀ := I.C) (O := cutOpsB I.toCutPalData)
    (hO := I.hO) (RQℓ := I.toCutPalData.RQl) (hRQℓ := RQl_rRealB I.toCutPalData) (RQ := I.RQ)
    (h_rq := RQ_rRealB I.toCutPalData) (gR := gRZ T R I.toCutPalData.Z) (hgR := gRZ_rRealB I.toCutPalData T R)
    (hzero := rReal_zero_cutPalB I.toCutPalData) (e := I.e) (tagTr := I.tagTr) (lineR := I.lineR) (C := CC)
    (sec := QSQ) (rS := d.rS) (hμ := (HQ).qCoordsQ_μ12 PRo PσL d.hlA2 d.hlX2 HS)
    (hA := (HQ).qCoordsQ_μ_even PRo PσL d.hlA2 d.hlX2 HS) (hXo := (HQ).qCoordsQ_μ_odd PRo PσL d.hlA2 d.hlX2 HS)
    (hL := (HQ).qCoordsQ_μ_line PRo PσL d.hlA2 d.hlX2 HS)
    (hsec0 := fun x t hx => (HQ).qSecQ_eq_zero PRo PσL d.hlA2 d.hlX2 HS x t hx)
    (offK := fun _ => physLineOff T R I.lineR d.gl) (uEt := d.uEt)
    (hpar := fun G' t a b c j i y h => cutQ_hpar (T := T) (R := R) (Pp := I.Pp) (gg := GG) (C₀ := I.C)
      (O := cutOpsB I.toCutPalData) (hO := I.hO) (RQℓ := I.toCutPalData.RQl) (hRQℓ := RQl_rRealB I.toCutPalData)
      (RQ := I.RQ) (h_rq := RQ_rRealB I.toCutPalData) (hzero := rReal_zero_cutPalB I.toCutPalData) (e := I.e)
      (lineR := I.lineR) (C := CC) (Ggen := d.Ggen) (Γ := d.Γ) (Γc := d.Γc) (γ := d.γ) (gl := d.gl)
      (sec := fun x t => (QSQ) x t + (QSA) x t) (rS := d.rS)
      d.hPa.hs d.hPa.hγ d.hPa.hgl0 d.hPa.hl d.hPa.hΓP d.hPa.hΨF d.hPL.hLG d.hPa.hzc G' t a b c j i y h)
    (hlive := d.hlive)
    (hfib := fun G' t a p q h0 hl hlaw => cutQ_hfib (T := T) (R := R) (Pp := I.Pp) (gg := GG) (C₀ := I.C)
      (O := cutOpsB I.toCutPalData) (hO := I.hO) (RQℓ := I.toCutPalData.RQl) (hRQℓ := RQl_rRealB I.toCutPalData)
      (RQ := I.RQ) (h_rq := RQ_rRealB I.toCutPalData) (hzero := rReal_zero_cutPalB I.toCutPalData) (e := I.e)
      (tagTr := I.tagTr) (lineR := I.lineR) (Pt := d.Pt) d.hFi.hPj d.hFi.hin d.hFi.hout d.hFi.hio d.hFi.hrd G' t a p q
      h0 hl hlaw)
    (hΨc := fun G' t c r r' h => cutQ_hΨc (T := T) (R := R) (Pp := I.Pp) (gg := GG) (C₀ := I.C)
      (O := cutOpsB I.toCutPalData) (hO := I.hO) (RQℓ := I.toCutPalData.RQl) (hRQℓ := RQl_rRealB I.toCutPalData)
      (RQ := I.RQ) (h_rq := RQ_rRealB I.toCutPalData) (hzero := rReal_zero_cutPalB I.toCutPalData) (e := I.e) G' t c r
      r' h)
    (huc := d.huc)
    (hΨp := fun G' z z' a h => cutQ_hΨp (T := T) (R := R) (Pp := I.Pp) (gg := GG) (C₀ := I.C)
      (O := cutOpsB I.toCutPalData) (hO := I.hO) (RQℓ := I.toCutPalData.RQl) (hRQℓ := RQl_rRealB I.toCutPalData)
      (RQ := I.RQ) (h_rq := RQ_rRealB I.toCutPalData) (hzero := rReal_zero_cutPalB I.toCutPalData) (e := I.e) G' z z' a
      h)
    (hup := d.hup) (hIK := d.hIK)
    (hK := fun G' t a b c j i => cutQ_hK (T := T) (R := R) (Pp := I.Pp) (gg := GG) (C₀ := I.C)
      (O := cutOpsB I.toCutPalData) (hO := I.hO) (RQℓ := I.toCutPalData.RQl) (hRQℓ := RQl_rRealB I.toCutPalData)
      (RQ := I.RQ) (h_rq := RQ_rRealB I.toCutPalData) (hzero := rReal_zero_cutPalB I.toCutPalData) (e := I.e)
      d.hEn.hKs d.hEn.hQl d.hEn.hQc d.hEn.hU d.hEn.hG d.hEn.hJ d.hEn.hAp d.hEn.hJL G' t a b c j i)
    (Q := cutQEpsSplitOf d) (εCup := cutQεCup T R I.tagTr I.lineR (rdOf PRo (SAd))) (hσc := R.hσ)
    (rd := rdOf PRo (SAd))
    (fun x l l' u t h hx => cutQCoordsOf_εS_frame I.toCutRecordCore R (HQ) d.hlA2 d.hlX2 x l l' u t h hx)
    (fun x l l' u hx => cutQCoordsOf_εS_ne I.toCutRecordCore R (HQ) d.hlA2 d.hlX2 x l l' u hx)
    (fun x v l hx => rdOf_ne PRo (SAd) x v l hx)
    (fun G' t k refs p q hq m hm hA => tOε_εCut_role PRo (physRoleOf T R) (physRoles_roleOf_coupon T R)
      (tagSteps I.tagTr) I.lineR (SAd) (cutQBlkSec I.toCutRecordCore R (V := G.V) (famA := G.famA) d.tg d.uC)
      (fun w τ b c => by
        show (SAd) τ.1 b + (d.uC (Fin.castAdd (physTables T R).letters ((physRoles T R).coupon (.block w))) τ b c).1 =
          (SAd) τ.1 b
        rw [d.hublk, add_zero])
      _ (List.ofFn t, List.ofFn t) k refs p q hq m hm hA)
    (fun G' t b r p _ _ _ m hm hA => tOε_εCut_reader PRo (physRoleOf T R) (tagSteps I.tagTr) I.lineR (SAd)
      (cutQBlkSec I.toCutRecordCore R (V := G.V) (famA := G.famA) d.tg d.uC) _ (List.ofFn t, List.ofFn t)
      ((PRo).letter b) r p m hm hA)
    (cupSecC_cutQεCup T R I.tagTr I.lineR (rdOf PRo (SAd)) (fun x v l hx => rdOf_ne PRo (SAd) x v l hx))

end Over

section Exist

/-- **The sectors of the cups with the support of the comparisons exist at every split** (`CutQCupSectorsExist`). -/
theorem cut_q_cup_sectors_exist : CutQCupSectorsExist := fun _ _ _ _ _ _ d => ⟨cutQCupSectorsOf d⟩

end Exist

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
