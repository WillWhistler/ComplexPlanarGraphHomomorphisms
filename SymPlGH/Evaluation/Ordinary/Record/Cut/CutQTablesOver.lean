module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQTablesC
public import SymPlGH.Evaluation.Ordinary.Record.Q.QCupCodeKernels
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQDataAt
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQCoordsSecs
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The tables of type Q over the split data at the cut

Lemmas 17.26 and 17.27 (the blocks of type Q).

Split data at the cut (`CutQSplitData`) carry the sector data of the bit split (`cutQEpsSplitOf`): the sector vectors
`cutQεC` read off the configurations, the sector vectors `epsOfA` of `A` at the sectors `qSecA`, and the port laws
and the sector laws of `cutQSplitAt`; the split `cutQSplitOfPhaseC` at these data is the split of the split data. So
the tables of type Q exist over the split (`cutQTablesAt`, `cutQTablesOfC`) from the read sectors of the strand
coordinates (`CutQCupSecsAt`), the sectors of the cups with the support of the comparisons (`CutQCupSectorsAt`) and a
T-frame whose atoms have the ribbon form at the good codes (`CutQTFrameAt`); the line parities give the offsets, the
bits `uC` of the split data give the cells, and the conjugation of the record field is the complex conjugation. When
these exist at every split, the tables of type Q exist over every split (`cutQTablesOverSplit_of`).
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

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


without_info_trees
open scoped Notation.PRo

without_info_trees
open scoped Notation.PσL

without_info_trees
open scoped SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PL_q

without_info_trees
open scoped Notation.PSig_2

without_info_trees
open scoped Notation.BF

without_info_trees
open scoped Notation.HQ

without_info_trees
open scoped Notation.GG

without_info_trees
open scoped Notation.PΦ_2

without_info_trees
open scoped Notation.HS

without_info_trees
open scoped Notation.PEx_2

without_info_trees
open scoped Notation.PGr_2

without_info_trees
open scoped Notation.CC

without_info_trees
open scoped Notation.QSQ

without_info_trees
open scoped Notation.QSA

without_info_trees
open scoped Notation.RdF

without_info_trees
open scoped Notation.FamR

without_info_trees
open scoped Notation.QBfG_2

without_info_trees
open scoped Notation.IdxC

without_info_trees
variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀} (I : CutRecordInputs T) (hμ : I.μ = 2)
  {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (G : CutQGauge I hμ R)

/-- **The split data at a gauge of type Q at the cut** (`CutQSplitData` at the generator of `CutRecordInputs`). -/
abbrev CutQSplitDataG : Type :=
  CutQSplitData I.toCutRecordCore R G.gauge.toCutGaugeQ I.C (cutOpsB I.toCutPalData) I.hO I.toCutPalData.RQl
    (RQl_rRealB I.toCutPalData) I.RQ (RQ_rRealB I.toCutPalData) (rReal_zero_cutPalB I.toCutPalData) I.e

without_info_trees
variable {I hμ R G} (d : CutQSplitDataG I hμ R G)

set_option maxHeartbeats 400000 in
open Classical in
/-- **The sector data of the bit split of split data** (`CutQEpsSplit`): the sector vectors `cutQεC` read off the
configurations, the sector vectors `epsOfA` of `A` at the sectors `qSecA` with their positions (`hsecA_epsOfA`), the
port laws of the atoms at `qSecQ + qSecA` (`cutQ_hX`) and the sector vectors of the nonzero bit blocks
(`cutQ_hεC_abs`, `CutGaugeQ.blockSecs_of_laws`): the arguments of `cutQSplitOfPhaseC` in `cutQSplitAt`. -/
def cutQEpsSplitOf :
    CutQEpsSplit (T := T) (R := R) (F := BF) (Pp := I.Pp) (gg := GG) (C₀ := I.C) (O := cutOpsB I.toCutPalData)
      (hO := I.hO) (RQℓ := I.toCutPalData.RQl) (hRQℓ := RQl_rRealB I.toCutPalData) (RQ := I.RQ)
      (h_rq := RQ_rRealB I.toCutPalData) (gR := gRZ T R I.toCutPalData.Z) (hgR := gRZ_rRealB I.toCutPalData T R)
      (hzero := rReal_zero_cutPalB I.toCutPalData) (e := I.e) (C := CC) (sec := QSQ) (rS := d.rS)
      (uEt := d.uEt) where
  εC := cutQεC I.toCutRecordCore R (V := G.V) (famA := G.famA) d.tg d.uC
  εOf := fun _ j i => epsOfA (QSA) ((PRo).letter .even) j i
  secA := QSA
  hsecA := fun a j i => hsecA_epsOfA PRo (QSA) (fun x t hx => (HQ).qSecA_eq_zero PRo PσL d.hlA2 d.hlX2 HS x t hx)
    a j i
  hXT := fun G' t a b c => cutQ_hX (T := T) (R := R) (Pp := I.Pp) (gg := GG) (C₀ := I.C)
    (O := cutOpsB I.toCutPalData) (hO := I.hO) (RQℓ := I.toCutPalData.RQl) (hRQℓ := RQl_rRealB I.toCutPalData)
    (RQ := I.RQ) (h_rq := RQ_rRealB I.toCutPalData) (hzero := rReal_zero_cutPalB I.toCutPalData) (e := I.e) (C := CC)
    (qL := d.qL) (qR := d.qR) (Ggen := d.Ggen) (Γc := d.Γc) (sec := fun x t => (QSQ) x t + (QSA) x t) (rS := d.rS)
    (uEt := d.uEt) d.hPL.hcolG d.hPL.hroot d.hPL.hcounit d.hPL.hcopy d.hPL.hsplit d.hPL.hcup d.hPL.hcap d.hPL.hGl
    d.hPL.hcomm d.hPL.hLG d.hPL.hrdG d.hPL.htw G' t a b c
  hεC := fun G' t a b c j i h => cutQ_hεC_abs I.toCutRecordCore R (HQ) d.hlA2 d.hlX2 I.C (cutOpsB I.toCutPalData)
    I.hO I.toCutPalData.RQl (RQl_rRealB I.toCutPalData) I.RQ (RQ_rRealB I.toCutPalData) (gRZ T R I.toCutPalData.Z)
    (gRZ_rRealB I.toCutPalData T R) (rReal_zero_cutPalB I.toCutPalData) I.e (RdF) (fun _ _ _ _ => rfl)
    d.hSe.hkeepL d.hSe.hkeepR d.Pt d.hFi.hPj d.tg d.hSe.hPtA d.hSe.hshift d.hSe.hLD d.rS d.hSe.hrSA d.hSe.hXTroot
    (cutQBlkSec I.toCutRecordCore R (V := G.V) (famA := G.famA) d.tg d.uC)
    ((HQ).blockSecs_of_laws PRo PσL d.hlA2 d.hlX2 I.tagTr d.tg d.Pt d.hSe.hPtA d.hSe.hshift (physRoleOf T R) (FamR)
      d.uC HS d.rS (physRoles_roleOf_coupon T R) d.hSe.hrSA d.hSe.hXTblk) G' t a b c j i h

/-- **The read sectors of the strand coordinates** (the premises `rdS`, `hW`, `hdual`, `h0` of `cutQTablesOfC`): the
sector of a strand coordinate is that of every coordinate its frame reaches, equal at the partner coordinate of the
dual letter, and zero off the typed `X`; on the typed `X` it is the sector `secV` of its multiplicity strand (`hX`),
which the inversion of the transitions keeps (`hsec`). -/
structure CutQCupSecsAt where
  rdS : ∀ y, Fin ((CC).sd ^ sOf PRo y) → Fin 2
  hW : ∀ x l l' c t, (CC).Q.W₀ (CC).crd x l l' c t ≠ 0 → rdS x c = (QSQ) x t
  hdual : ∀ x c, rdS ((PRo).letter (CompiledLetter.dualL x)) (relPartner PRo (sOf_dualL PRo) (CC).crd x c) =
    rdS ((PRo).letter x) c
  h0 : ∀ y c, ¬ QIsX PRo y → rdS y c = 0
  secV : Fin (CC).sd → Fin 2
  hsec : ∀ v, secV (jinv (CC).crd v) = secV v
  hX : ∀ b c (h : multIdx b < sOf PRo ((PRo).letter (.odd b))),
    rdS ((PRo).letter (.odd b)) c = secV (finFunctionFinEquiv.symm c ⟨multIdx b, h⟩)

/-- **The sectors of the cups and the support of the comparisons** (the premises `εCup` and `hES` of
`cutQTablesOfC`): the sectors of the legs of the cups read off the configurations and the label values, and at every
group of every graph the states of the rotations of its comparison supported on the sectors read off the cups
(`QCmpSecSupp`). -/
structure CutQCupSectorsAt where
  εCup : ∀ a' : Fin (physTables T R).letters, Config I.D → I.J₀ → LabVal I.D (1 + 2 * Lf.period) →
    LabVal I.D (1 + 2 * Lf.period) → SecW PRo [qDualLetter PRo a', a'] []
  hES : ∀ (G' : NonemptyConnectedPublicGraphInput) j
      (g : Group Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)),
      (PGr G')[j]? = some g →
      ∀ (l r : List (CompiledLetter Lf.period))
      (eb : Expr (physTables T R).signature ([CompiledLetter.even].map (PRo).letter)
        ((l ++ g.role.input ++ r).map (PRo).letter)),
      buildLayers PRo [.even] (((PGr G').take j).flatMap (Group.layers (PRo).words)) =
        some ⟨l ++ g.role.input ++ r, eb⟩ →
      l.length = g.posOf → ∀ (a b : Fin (tagCount (PEx G')) → Fin I.D) (x : I.J₀),
      QCmpSecSupp PRo (physRoleOf T R) I.tagTr I.lineR (sOf_dualL PRo) (CC).Cq.μx (CC).spS (CC).crd (CC).εS
        (QBfG G') ((CutQSplitData.split d).hsupp G') R.σ (cupSecC PRo εCup) a b x
        ((qLegXs (l ++ g.role.input ++ r) (prefixStateL PRo (stdConfig (PRo).words) (PGr G') j).2.2.1).take g.posOf)
        (((qLegXs (l ++ g.role.input ++ r)
          (prefixStateL PRo (stdConfig (PRo).words) (PGr G') j).2.2.1).drop g.posOf).take g.role.input.length)
        ((l ++ g.role.input ++ r).drop (g.posOf + g.role.input.length))
        (castP rfl (congrArg (List.map (PRo).letter) (qLegXs_split (l ++ g.role.input ++ r) _ _ _))
          (decorateL (compiledRefsL PRo (stdConfig (PRo).words) (PGr G'))
            (compiledReaderRefsL PRo (stdConfig (PRo).words) (PGr G')) (prefixExpr PRo eb) 0 0))

without_info_trees
variable (rdS : ∀ y, Fin ((CC).sd ^ sOf PRo y) → Fin 2)
  (εCup : ∀ a' : Fin (physTables T R).letters, Config I.D → I.J₀ → LabVal I.D (1 + 2 * Lf.period) →
    LabVal I.D (1 + 2 * Lf.period) → SecW PRo [qDualLetter PRo a', a'] [])

/-- **A T-frame of type Q at the cut** (the T-frame premises of `cutQTablesOfC`): code letters, slot tables with
their parities, local entries and a cell program, a predicate of good codes holding at the coupon codes and at the
atoms of the comparisons with good references (`CodeGood`) and readers on the sort letters (`SortReaders`),
homogeneity of the moves of the good codes (`hHcode`) and the ribbon form of the good codes at the indices read off
the codes with the cups at the sectors of `εCup` and the strand sectors `rdS` (`hRcode`). -/
structure CutQTFrameAt where
  m : ℕ
  Rq : ℕ
  [nzR : NeZero Rq]
  codeLetter : Fin m → Fin 4 → Fin m
  par : Fin (CC).sd → ZMod 2
  Tab : Fin m → Matrix (Fin (CC).sd) (Fin (CC).sd) R.L.K
  qT : Bool × Fin ((PSig).coupons + (physTables T R).letters) → List (LocalEntry m Rq × Bool)
  tabQ : Program (Fin (Fintype.card I.J₀) × (Fin Rq × Fin ((PSig).coupons + (physTables T R).letters) ×
        ConfigL I.D (1 + 2 * Lf.period)))
      (Fin m × ZMod 2) (cellLAtBits Rq ((PSig).coupons + (physTables T R).letters) I.D (1 + 2 * Lf.period)
        (Fintype.card I.J₀))
      (prodBitEncoding (finBitEncoding m) zBits)
  Good : QCode (PSig).coupons (physTables T R).letters (1 + 2 * Lf.period) → Prop
  hGoodK : ∀ (b : Bool) (k : Fin (PSig).coupons) (rs : TagRefsL (1 + 2 * Lf.period)),
    CodeGood (T := physTables T R) (N := Lf.period) (b, Fin.castAdd (physTables T R).letters k, rs) →
      SortReaders PRo (Fin.castAdd (physTables T R).letters k, rs) →
        Good (b, Fin.castAdd (physTables T R).letters k, rs)
  hGoodCmp : ∀ (Lx Ux : List (CompiledLetter Lf.period × LabRef (1 + 2 * Lf.period)))
    (r : List (CompiledLetter Lf.period))
    (P : RefExprL PSig (1 + 2 * Lf.period) [] ((Lx.map Prod.fst ++ Ux.map Prod.fst ++ r).map (PRo).letter)),
    ∀ o ∈ PExpr.atoms (qCmpExpr PRo Lx Ux r P), CodeGood (T := physTables T R) (N := Lf.period) o →
      SortReaders PRo o.2 → Good o
  hHcode : ∀ (z : List (Fin I.D) × List (Fin I.D)) (j : Fin (Fintype.card I.J₀))
    (o : QCode (PSig).coupons (physTables T R).letters (1 + 2 * Lf.period)), Good o →
    ∀ (c : Fin 4), ∀ tb ∈ qAtomQC qT o,
      MoveHomog par (codeMove Tab (qCodeInst (instantiateRefL (tabOfProgramAt tabQ j) z) codeLetter [c]
        (tb.1, (tb.2, 0))))
  hRcode : ∀ (G' : NonemptyConnectedPublicGraphInput) (a b : Fin (tagCount (PEx G')) → Fin I.D) (x : I.J₀),
    AtomForm (inp := fun ow : {o // Good o} × ZMod 4 => qInpQ PRo ow.1.1) (out := fun ow => qOutQ PRo ow.1.1) par
      (sOf PRo)
      (fun ow => ∑ τ, qWeight (sqrtNegOne R.f) ow.2 τ •
        qM₀CE PRo (physRoleOf T R) I.tagTr I.lineR (E := fun _ => Unit) R.σ (sOf PRo)
          (fun t pa => qM₀TableK ((CC).Q.W₀ (CC).crd) R.L.complexEmbedding ((CutQSplitData.split d).Sq G' t) pa.1)
          (fun y l m g τ => qRelM₀ε PRo (sOf_dualL PRo) (CC).crd (K := R.L.K) rdS (CC).εS y l m g τ) a b x
          ⟨ow.1.1, IdxC εCup a b x ow.1.1⟩ τ)
      (qAtomProg (fun o : {o // Good o} => qAtomQC qT o.1)
        (instantiateRefL (tabOfProgramAt tabQ (Fintype.equivFin I.J₀ x)) (List.ofFn a, List.ofFn b)) codeLetter Tab)

attribute [instance] CutQTFrameAt.nzR

set_option maxHeartbeats 4000000 in
open Classical in
/-- **The tables of type Q over the split of split data** (`cutQTablesOfC` at `cutQEpsSplitOf`): the offsets of the
line parities of the split data, its bits `uC` (`CutQSplitData.huC`), the sign of `rS` (`CutQSplitData.hrS`), the
conjugation of the record field (`PhysRecordField.hσ`), `i` read on the range of the embedding (`hRI`), the read
sectors, the sectors of the cups and a T-frame. -/
def cutQTablesAt (hRI : R.L.complexEmbedding (R.f Complex.I) = Complex.I) (Rd : CutQCupSecsAt d)
    (Ec : CutQCupSectorsAt d) (Tf : CutQTFrameAt d Rd.rdS Ec.εCup) :
    CutQTables T R BF I.Pp GG I.C (cutOpsB I.toCutPalData) I.hO I.toCutPalData.RQl (RQl_rRealB I.toCutPalData) I.RQ
      (RQ_rRealB I.toCutPalData) (gRZ T R I.toCutPalData.Z) (gRZ_rRealB I.toCutPalData T R)
      (rReal_zero_cutPalB I.toCutPalData) I.e I.tagTr I.lineR (CutQSplitData.split d) :=
  cutQTablesOfC (T := T) (R := R) (F := BF) (Pp := I.Pp) (gg := GG) (C₀ := I.C) (O := cutOpsB I.toCutPalData)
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
    (Q := cutQEpsSplitOf d) (offK₀ := physLineOff T R I.lineR d.gl) (hoffK := fun _ => rfl) (uC := d.uC)
    (huC := d.huC) (εCup := Ec.εCup) (rdS := Rd.rdS) (hW := Rd.hW) (hdual := Rd.hdual) (h0 := Rd.h0)
    (hσc := R.hσ) (hRI := hRI) (hrS := d.hrS) (codeLetter := Tf.codeLetter) (par := Tf.par) (Tab := Tf.Tab)
    (qT := Tf.qT) (tabQ := Tf.tabQ) (hs := sOf_pos PRo) (Good := Tf.Good)
    (hGoodK := Tf.hGoodK) (hGoodCmp := Tf.hGoodCmp) (hHcode := Tf.hHcode) Tf.hRcode Ec.hES

end Over

section Exist

/-- **The read sectors of the strand coordinates exist at every split** (`CutQCupSecsAt`). -/
def CutQCupSecsExist : Prop :=
  ∀ {q : ℕ} {P : Presentation q}
    {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
    {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
    {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
    {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
    (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) (I : CutRecordInputs T) (hμ : I.μ = 2) {extra : Finset ℂ}
    (R : PhysRecordField P (physCover T extra)) (G : CutQGauge I hμ R) (d : CutQSplitDataG I hμ R G),
    Nonempty (CutQCupSecsAt d)

/-- **The sectors of the cups with the support of the comparisons exist at every split** (`CutQCupSectorsAt`). -/
def CutQCupSectorsExist : Prop :=
  ∀ {q : ℕ} {P : Presentation q}
    {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
    {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
    {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
    {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
    (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) (I : CutRecordInputs T) (hμ : I.μ = 2) {extra : Finset ℂ}
    (R : PhysRecordField P (physCover T extra)) (G : CutQGauge I hμ R) (d : CutQSplitDataG I hμ R G),
    Nonempty (CutQCupSectorsAt d)

/-- **T-frames of type Q exist at every split, read sectors and sectors of the cups** (`CutQTFrameAt`). -/
def CutQTFramesExist : Prop :=
  ∀ {q : ℕ} {P : Presentation q}
    {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
    {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
    {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
    {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
    (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) (I : CutRecordInputs T) (hμ : I.μ = 2) {extra : Finset ℂ}
    (R : PhysRecordField P (physCover T extra)) (hRI : R.L.complexEmbedding (R.f Complex.I) = Complex.I)
    (G : CutQGauge I hμ R)
    (d : CutQSplitDataG I hμ R G) (Rd : CutQCupSecsAt d) (Ec : CutQCupSectorsAt d),
    Nonempty (CutQTFrameAt d Rd.rdS Ec.εCup)

open Classical in
/-- **The read sectors of the strand coordinates exist at every split**: the sector read on the multiplicity strand
(`qSecStrand`, `cutQCoordsOf_secStrand_frame`, `cutQCoordsOf_secStrand_dual`, `cutQCoordsOf_secStrand_zero`), the
sector of a strand value `qSecV` (`qSecV_jinv`, `qSecStrand_odd`). -/
theorem cut_q_cup_secs_exist : CutQCupSecsExist := by
  intro q P Lf hdiag scale frt r₀ hr₀ hrh₀ hW₀ _ T I hμ extra R G d
  exact
    ⟨{ rdS := qSecStrand (ρ := physRoles T R) (σ' := physLetterT T R) (P := I.Pp) (G' := I.Gy (cutL .even))
          (Blk := I.Blk) (B := I.B) (Mq := qMultStd (cutKXQ I)) (CutQSplitData.coords d).crd
       hW := fun x l l' c t h => cutQCoordsOf_secStrand_frame I.toCutRecordCore R G.gauge.toCutGaugeQ d.hlA2 d.hlX2 x l
         l' c t h
       hdual := fun x c => cutQCoordsOf_secStrand_dual I.toCutRecordCore R G.gauge.toCutGaugeQ d.hlA2 d.hlX2 x c
       h0 := fun y c hy => cutQCoordsOf_secStrand_zero I.toCutRecordCore R G.gauge.toCutGaugeQ d.hlA2 d.hlX2 y c hy
       secV := qSecV (σ' := physLetterT T R) (P := I.Pp) (G' := I.Gy (cutL .even)) (Blk := I.Blk) (B := I.B)
         (Mq := qMultStd (cutKXQ I)) (CutQSplitData.coords d).crd
       hsec := qSecV_jinv (σ' := physLetterT T R) (P := I.Pp) (G' := I.Gy (cutL .even)) (Blk := I.Blk) (B := I.B)
         (Mq := qMultStd (cutKXQ I)) (CutQSplitData.coords d).crd
       hX := fun b c h => qSecStrand_odd (ρ := physRoles T R) (σ' := physLetterT T R) (P := I.Pp)
         (G' := I.Gy (cutL .even)) (Blk := I.Blk) (B := I.B) (Mq := qMultStd (cutKXQ I)) (CutQSplitData.coords d).crd
         b c h }⟩

/-- **The tables of type Q exist over every split** (`cutQTablesAt`) at the read sectors `cut_q_cup_secs_exist`, from the
sectors of the cups and the T-frames; `i` is read on the range of the embedding of a record field covering the assembly
(`CutQEntries.hRf`, `CutQEntries.hIK`). -/
theorem cutQTablesOverSplit_of (hEc : CutQCupSectorsExist) (hTf : CutQTFramesExist) : CutQTablesOverSplit := by
  intro q P Lf hdiag scale frt r₀ hr₀ hrh₀ hW₀ _ T I hμ extra R G hE s φ hTw hBL d
  obtain ⟨Rd⟩ := cut_q_cup_secs_exist T I hμ R G d
  obtain ⟨Ec⟩ := hEc T I hμ R G d
  obtain ⟨Tf⟩ := hTf T I hμ R (hE.hRf _ hE.hIK) G d Rd Ec
  exact ⟨cutQTablesAt d (hE.hRf _ hE.hIK) Rd Ec Tf⟩

end Exist

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
