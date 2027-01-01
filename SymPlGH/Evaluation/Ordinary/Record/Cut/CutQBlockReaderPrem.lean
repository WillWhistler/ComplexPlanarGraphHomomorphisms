module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQTablesOver
public import SymPlGH.Evaluation.Ordinary.Record.Q.QCutPhysPrem
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QReaderBitsMask
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The premises of the block tables at the cut from the split data, type Q

A collected block has the line states beside the sort identity, so it commutes with this reader by interchange;
the blocks of type Q (Lemmas 17.26 and 17.27).

At split data of type Q at the cut the families of the collected blocks commute with the projectors `Pt` of the tags
at their sort ports (`cutQ_hcommPt`: `phys_blk_f` at the law of the controlled projectors `physLegLaw_blockB`, the reader
projectors being the projectors of the tags). The fibre family of the configured data at a tuple of tags is the family
configured by `Pt` (`cutQ_PKs_eq`), so the laws of the readers of the split data, which hold at every tuple of tags,
make the bit blocks of the readers of the configured family multiples of their phase bit parts at the sectors read
off their configurations (`cutQ_bitBlocks_readers`, from `bitBlocks_readers`); at the reader of `A` and one tag these
are the bit parts `cutQBtz` at the twists `cutQτz` (`cutQ_hbbz`).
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

section Prem

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀} {I : CutRecordInputs T} {hμ : I.μ = 2}
  {extra : Finset ℂ} {R : PhysRecordField P (physCover T extra)} {G : CutQGauge I hμ R}

open scoped Notation.PRo Notation.PσL SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PL Notation.PSig_2
  Notation.BF Notation.HQ Notation.GG Notation.PΦ_2 Notation.PC_PKs Notation.HS Notation.RdF Notation.FamR

variable (d : CutQSplitDataG I hμ R G)

open scoped Notation.QCQ Notation.QSQ Notation.QSA Notation.SA_CFz

/-- **The families of the collected blocks commute with the projectors of the tags at the cut** (the hypothesis
`hcomm` of the block tables at `Pgt := Pt`): the families commute with the reader projectors of their sort ports, the
law of the controlled projectors holding at the collected blocks (`phys_blk_f`, `physLegLaw_blockB`), and the reader
projectors are the projectors `Pt` of the tags (`CutQFibLaws.hPj`). -/
theorem cutQ_hcommPt (z : List (Fin I.D)) (w : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀) :
    FamComm PRo PΦ PL (ptAt PΦ PL d.Pt z) (FamR z) (.block w) := by
  have h := phys_blk_f T R (cutPalB I.toCutPalData) PΦ PC (cutOpsB I.toCutPalData) I.toCutPalData.RQl
    (RQl_rRealB I.toCutPalData) I.e (gRZ T R I.toCutPalData.Z) (gRZ_rRealB I.toCutPalData T R) RdF I.hO.gauge
    (rReal_zero_cutPalB (pd := I.toCutPalData)) (physLegLaw_blockB I.toCutPalData T R) z.get w
  rw [d.hFi.hPj z.get, List.ofFn_get] at h
  exact h

/-- **The fibre family of the configured data at a tuple of tags is the family configured by the projectors of the
tags** at the cut (`physHΨ_pt` with the reader projectors `Pt` of the split data). -/
theorem cutQ_PKs_eq {kt : ℕ} (t : Fin kt → Fin I.D) :
    (fun a => (PKs a).Ψ (tagPointAt (CompiledLetter Lf.period) I.e t (PKs a).idx)) =
      cfgFamily PRo (physRoleOf T R) PΦ PL (ptAt PΦ PL d.Pt (List.ofFn t)) (ptAt PΦ PL d.Pt (List.ofFn t))
        (FamR (List.ofFn t)) :=
  funext fun a => physHΨ_pt T R (cutPalB I.toCutPalData) I.Pp GG PC (cutOpsB I.toCutPalData) I.toCutPalData.RQl
    (RQl_rRealB I.toCutPalData) I.toCutPalData.RQl (RQl_rRealB I.toCutPalData) (gRZ T R I.toCutPalData.Z)
    (gRZ_rRealB I.toCutPalData T R) (rReal_zero_cutPalB I.toCutPalData) RdF I.RQ (RQ_rRealB I.toCutPalData) I.e
    I.hO.gauge (fun _ _ _ _ => rfl) d.Pt d.hFi.hPj (fun z t' => by rw [d.hFi.hPj z]) t a

/-- **The phase bit parts of the atoms at a list of tags at the cut**: at the sector vectors `cutQεC` and the bits
`uC` of the split data read off the configurations of the references at the list, with the line parities. -/
def cutQBtz [DecidablePred (QIsX PRo)] (z : List (Fin I.D)) (a : RefAtom PSig) (b c : I.J₀) (τ : Fin 2) :
    Matrix (WordIdx (QCQ).μx ((PSig).output a.1)) (WordIdx (QCQ).μx ((PSig).input a.1)) ℂ :=
  atomBtE PRo d.rS (QCQ) (physRoleOf T R) (physRoles_coupon_roleOf T R) (tOε PRo) (tIε PRo)
    (fun a' => physLineOff T R I.lineR d.gl a'.1)
    (fun a' b' c' => d.uC a'.1 (refConfig (z, z) a'.2) b' c')
    ⟨a, cutQεC I.toCutRecordCore R (V := G.V) (famA := G.famA) d.tg d.uC a.1 (refConfig (z, z) a.2) b c⟩ b c τ

/-- **The twists of the atoms at the cut**: the sectors `qSecQ` at their hubs. -/
def cutQτz [DecidablePred (QIsX PRo)] (_ : List (Fin I.D)) (a : RefAtom PSig) (b c : I.J₀)
    (j : WordIdx (QCQ).dim₀ ((PSig).output a.1)) (i : WordIdx (QCQ).dim₀ ((PSig).input a.1)) : Fin 2 :=
  hubSec (QCQ) (QSQ) (atomHub PRo (physRoleOf T R) (physRoles_coupon_roleOf T R)) a b c j i

set_option maxHeartbeats 800000 in
open Classical in
/-- **The bit blocks of the readers of the configured family at the cut are multiples of their phase bit parts at the
sectors read off their configurations** (Lemmas 17.27 and 17.26), at every tuple of tags: the port laws of the
readers (`CutQPortLaws.hrdG`, `hcomm`, `hLG`), the totals of their bit blocks (`CutQParLaws`) and the sectors of the
readers of `A` (`cutQ_readSecs`, with those of the root and the collected blocks, `CutQSecLaws.hXTroot`, `hXTblk`)
hold at every tuple of tags (`bitBlocks_readers`). -/
theorem cutQ_bitBlocks_readers {kt : ℕ} (t : Fin kt → Fin I.D) (x : Fin (physTables T R).letters) (r : TagRefs)
    (b c : I.J₀) (j : WordIdx (QCQ).dim₀ ((PSig).output (Fin.natAdd (physTables T R).signature.coupons x)))
    (i : WordIdx (QCQ).dim₀ ((PSig).input (Fin.natAdd (physTables T R).signature.coupons x))) :
    ∃ s : ℂ, bitBlk (QCQ).sp ((CFz (List.ofFn t)) (Fin.natAdd (physTables T R).signature.coupons x, r) b c) j i =
      s • atomBtC PRo d.rS (QCQ) (physRoleOf T R) (physRoles_coupon_roleOf T R)
        (physLineOff T R I.lineR d.gl) (cutQεC I.toCutRecordCore R (V := G.V) (famA := G.famA) d.tg d.uC)
        (fun t' a' b' c' => d.uC a'.1 (refConfig (List.ofFn t', List.ofFn t') a'.2) b' c') t
        (Fin.natAdd (physTables T R).signature.coupons x, r) b c
        (hubSec (QCQ) (QSQ) (atomHub PRo (physRoleOf T R) (physRoles_coupon_roleOf T R))
          (Fin.natAdd (physTables T R).signature.coupons x, r) b c j i) := by
  have hRA := cutQ_readerAbsorbs I.toCutRecordCore R (HQ) I.C I.toCutPalData.RQl (RQl_rRealB I.toCutPalData)
    (gRZ T R I.toCutPalData.Z) (gRZ_rRealB I.toCutPalData T R) I.e RdF d.hSe.hkeepL d.hSe.hkeepR d.Pt d.hFi.hPj
  have hRead := cutQ_readSecs I.toCutRecordCore R (HQ) (gRZ T R I.toCutPalData.Z) (gRZ_rRealB I.toCutPalData T R)
    RdF d.Pt hRA d.tg d.hSe.hPtA d.hSe.hshift
  have hRoot := (HQ).rootSecs_of_law PRo PσL d.hlA2 d.hlX2 (Pt := d.Pt) (roleOf := physRoleOf T R) (Fam := FamR) HS
    d.rS d.hSe.hrSA d.hSe.hXTroot
  have hBlock := (HQ).blockSecs_of_laws PRo PσL d.hlA2 d.hlX2 I.tagTr d.tg d.Pt d.hSe.hPtA d.hSe.hshift
    (physRoleOf T R) FamR d.uC HS d.rS (physRoles_roleOf_coupon T R) d.hSe.hrSA d.hSe.hXTblk
  have hXTr : ∀ (t' : Fin kt → Fin I.D) (y : Fin (physTables T R).letters) (r' : TagRefs) (b' c' : I.J₀),
      ∀ rl ∈ pairRels false false true true 0 0 false 0 0,
        KHolds (QCQ) (fun x t => (QSQ) x t + (QSA) x t) d.rS
          ((CFz (List.ofFn t')) (Fin.natAdd (physTables T R).signature.coupons y, r') b' c') rl := by
    intro t' y r' b' c' rl hrl
    have h := kHolds_reader_live T R I.Pp GG (rReal_zero_cutPalB I.toCutPalData) PC (cutOpsB I.toCutPalData)
      I.hO.gauge I.toCutPalData.RQl (RQl_rRealB I.toCutPalData) I.RQ (RQ_rRealB I.toCutPalData) I.e d.Ggen
      (fun x => gradingOp (d.Γc x)) d.hPL.hGl (fun x s s' h => labelDiag_gradFam d.Γc 0 x s s' h) d.hPL.hcomm
      d.hPL.hLG d.hPL.hrdG t' y r' b' c' rl hrl
    rw [cutQ_PKs_eq d t'] at h
    exact h
  have hparR : ∀ (t' : Fin kt → Fin I.D) (y : Fin (physTables T R).letters) (r' : TagRefs) (b' c' : I.J₀) j' i'
      (yb : WordIdx (QCQ).μx ((PSig).output (Fin.natAdd (physTables T R).signature.coupons y)) ×
        WordIdx (QCQ).μx ((PSig).input (Fin.natAdd (physTables T R).signature.coupons y))),
      bitBlk (QCQ).sp ((CFz (List.ofFn t')) (Fin.natAdd (physTables T R).signature.coupons y, r') b' c') j' i'
          yb.1 yb.2 ≠ 0 →
        bitSum ((PSig).output (Fin.natAdd (physTables T R).signature.coupons y))
          ((PSig).input (Fin.natAdd (physTables T R).signature.coupons y)) yb =
            physLineOff T R I.lineR d.gl (Fin.natAdd (physTables T R).signature.coupons y) b' c' := by
    intro t' y r' b' c' j' i' yb hne
    rw [← cutQ_PKs_eq d t'] at hne
    exact physKron_bitSum T R (cutPalB I.toCutPalData) PΦ PC (cutOpsB I.toCutPalData) I.toCutPalData.RQl
      (RQl_rRealB I.toCutPalData) I.RQ (RQ_rRealB I.toCutPalData) (gRZ T R I.toCutPalData.Z)
      (gRZ_rRealB I.toCutPalData T R) (rReal_zero_cutPalB I.toCutPalData) I.hO.gauge I.e I.lineR d.Γ d.Γc d.γ d.gl
      d.Ggen d.hPa.hs d.hPa.hγ d.hPa.hgl0 d.hPa.hl d.hPa.hΓP d.hPa.hΨF d.hPL.hLG d.hPa.hzc t'
      (Fin.natAdd (physTables T R).signature.coupons y, r') b' c' j' i' yb hne
  have hεCr : ∀ (t' : Fin kt → Fin I.D) (y : Fin (physTables T R).letters) (r' : TagRefs) (b' c' : I.J₀) j' i',
      bitBlk (QCQ).sp ((CFz (List.ofFn t')) (Fin.natAdd (physTables T R).signature.coupons y, r') b' c') j' i' ≠ 0 →
        epsOfA (QSA) ((PRo).letter .even) j' i' =
          cutQεC I.toCutRecordCore R (V := G.V) (famA := G.famA) d.tg d.uC
            (Fin.natAdd (physTables T R).signature.coupons y) (refConfig (List.ofFn t', List.ofFn t') r') b' c' :=
    fun t' y r' b' c' j' i' hne => (HQ).epsOfA_cfg_eq_εCut PRo PσL d.hlA2 d.hlX2 (tagTr := I.tagTr) (tg := d.tg)
      (Pt := d.Pt) (hPtA := d.hSe.hPtA) (hshift := d.hSe.hshift) (roleOf := physRoleOf T R)
      (hcoup := physRoles_coupon_roleOf T R) (hinj := physRoles_roleOf_coupon T R) (lineR := I.lineR)
      (hL := d.hSe.hLD) (Fam := FamR) (rootSec := fun _ _ _ => 0) (readSec := fun τ b _ => (SA) τ.1 b)
      (blkSec := cutQBlkSec I.toCutRecordCore R (V := G.V) (famA := G.famA) d.tg d.uC) HS hRoot hBlock hRead t'
      (Fin.natAdd (physTables T R).signature.coupons y, r') b' c' j' i' hne
  exact bitBlocks_readers PRo d.rS (QCQ) ((HQ).qCoordsQ_μ12 PRo PσL d.hlA2 d.hlX2 HS)
    ((HQ).qCoordsQ_μ_even PRo PσL d.hlA2 d.hlX2 HS) ((HQ).qCoordsQ_μ_odd PRo PσL d.hlA2 d.hlX2 HS)
    ((HQ).qCoordsQ_μ_line PRo PσL d.hlA2 d.hlX2 HS) (physRoleOf T R) (physRoles_coupon_roleOf T R) (QSQ)
    (fun x t hx => (HQ).qSecQ_eq_zero PRo PσL d.hlA2 d.hlX2 HS x t hx) (physLineOff T R I.lineR d.gl)
    (cutQεC I.toCutRecordCore R (V := G.V) (famA := G.famA) d.tg d.uC)
    (fun _ _ j' i' => epsOfA (QSA) ((PRo).letter .even) j' i') (fun t' => CFz (List.ofFn t'))
    (fun t' a' b' c' => d.uC a'.1 (refConfig (List.ofFn t', List.ofFn t') a'.2) b' c') (QSA)
    (fun _ a' j' i' => hsecA_epsOfA PRo (QSA)
      (fun x t hx => (HQ).qSecA_eq_zero PRo PσL d.hlA2 d.hlX2 HS x t hx) a' j' i')
    hXTr hparR hεCr t x r b c j i

open Classical in
/-- **The bit blocks of the reader of `A` at one tag are multiples of its phase bit part at the cut** (the hypothesis
`hbbz` of the block tables at `Pgt := Pt`, with `Btz := cutQBtz`, `τz := cutQτz`): `cutQ_bitBlocks_readers` at the
tuple of the tag. -/
theorem cutQ_hbbz (v : Fin I.D) (l : I.J₀)
    (j : WordIdx (QCQ).dim₀ ((PSig).output (Fin.natAdd (physTables T R).signature.coupons ((PRo).letter .even))))
    (i : WordIdx (QCQ).dim₀ ((PSig).input (Fin.natAdd (physTables T R).signature.coupons ((PRo).letter .even)))) :
    ∃ c : ℂ, bitBlk (QCQ).sp ((CFz [v]) (Fin.natAdd (physTables T R).signature.coupons ((PRo).letter .even),
        readerRefs 0) l (I.tagTr v • l)) j i =
      c • cutQBtz d [v] (Fin.natAdd (physTables T R).signature.coupons ((PRo).letter .even), readerRefs 0) l
        (I.tagTr v • l) (cutQτz d [v] (Fin.natAdd (physTables T R).signature.coupons ((PRo).letter .even),
          readerRefs 0) l (I.tagTr v • l) j i) := by
  have h := cutQ_bitBlocks_readers d [v].get ((PRo).letter .even) (readerRefs 0) l (I.tagTr v • l) j i
  rw [List.ofFn_get] at h
  exact h

end Prem

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
