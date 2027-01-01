module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQSplitData
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQEntryLawsOf
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQFibLawsOf
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQBlkX
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The split data at the type-Q cut from the port laws and the totals

Lemmas 17.26 and 17.27 (the blocks of type Q).

At a coherent matrix-unit gauge of type Q at the cut the split data are fixed by the gauge up to the port laws, the
totals and the vanishing off the live tuples: the projectors of the tags `cutQPt`, the tags `I.tagIx` of `A`, the
entry laws from the entries of the fibre (`cutQEntryLaws_of`), the fibre laws (`cutQFibLaws_of`), the absorption of
the controlled projectors (`cutQ_hkeepL`, `cutQ_hkeepR`), the steps and the coordinates of the tags (`cutQ_hshift`,
`cutQ_hPtA`) and the lines of the gauge data of the tags (`cutGaugeTagsQ`) (`cutQSplitDataOf`).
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

section SplitDataOf

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0}
  [NeZero Lf.period] {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀} (I : CutRecordInputs T)
  {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq
attribute [local instance] CutRecordCore.fJ CutRecordCore.dJ CutRecordCore.fGy CutRecordCore.dGy
attribute [local instance] CutRecordCore.gG CutRecordCore.fG CutRecordCore.dG CutRecordCore.aG
attribute [local instance] CutRecordCore.fBlk CutRecordCore.dBlk CutRecordCore.nB CutRecordCore.nD
attribute [local instance] CutQCoords.dec CutQCoords.grp CutQCoords.deq CutQCoords.nz

variable {K₀ : ℕ} [NeZero K₀]
  {V : ∀ (y : PLetter Lf.period) (l m : I.J₀), Matrix (I.Rg.Idx (.letter y) l m) (I.Rg.Idx (.letter y) l m) ℂ}
  {famA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → I.Gy (cutL .even)}
  {multA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → Fin 2}
  {rowA colA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → Fin I.B}
  {blkX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → I.Blk × I.Blk}
  {rowX colX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Fin I.B}
  {multX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Fin (2 * (2 * (2 * K₀)))}
  {liveX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Bool}
  {πX : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL (.odd true))) l m ≃ I.Rg.Idx (.letter (cutL (.odd false))) m l}
  {lA GrA : ∀ l m : I.J₀, Matrix (I.Rg.Idx (.letter (cutL .even)) l m) (I.Rg.Idx (.letter (cutL .even)) l m) ℂ}
  {lX rX GrX : ∀ (b : Bool) (l m : I.J₀), Matrix (I.Rg.Idx (.letter (cutL (.odd b))) l m)
    (I.Rg.Idx (.letter (cutL (.odd b))) l m) ℂ}

variable (hQ : CutGaugeQ (physRoles T R) I.Pp (physLetterT T R) (cutLB T R) I.mL I.mR (I.Tf (cutL .even))
    (I.ιA (cutL .even)) I.blkOf (fun b l m => I.readProjL R (.odd b) l m) V famA multA rowA colA blkX rowX colX
    multX liveX πX lA GrA lX rX GrX (qMultStd K₀))
  (hlA2 : ∀ l m, lA l m * lA l m = 1) (hlX2 : ∀ b l m, lX b l m * lX b l m = I.readProjL R (.odd b) l m)


open scoped Notation.PRo Notation.PσL SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PL_q Notation.PSig_2
  Notation.KR Notation.PΦ_3 Notation.HS Notation.PEx

set_option hygiene false in
local notation "PFam" G:max t:max =>
  (physKFam T R (cutPalB I.toCutPalData) I.Pp (FibreGauge.ofLetters I.Rg V hQ.unitary)
    (CodeFibre.gauge I.Pp (FibreGauge.ofLetters I.Rg V hQ.unitary) I.C) (cutOpsB I.toCutPalData) I.hO.gauge
    I.toCutPalData.RQl (RQl_rRealB I.toCutPalData) I.toCutPalData.RQl (RQl_rRealB I.toCutPalData)
    (gRZ T R I.toCutPalData.Z) (gRZ_rRealB I.toCutPalData T R) (rReal_zero_cutPalB I.toCutPalData) I.RQ
    (RQ_rRealB I.toCutPalData) I.e G t)

set_option hygiene false in
local notation "FamR" => (physFam T R (cutPalB I.toCutPalData) (gRZ T R I.toCutPalData.Z)
  (gRZ_rRealB I.toCutPalData T R) (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hQ.unitary)))
  (fun (x : Fin (physTables T R).letters) (v : Fin I.D) (b c : I.J₀) =>
    codeCompOf (CodeFibre.gauge I.Pp (FibreGauge.ofLetters I.Rg V hQ.unitary) I.C)
      ⟨I.RQ x, (RQ_rRealB I.toCutPalData x).mem⟩ b c (I.e v)))

set_option hygiene false in
local notation "Pq" => (cutQPt I.toCutRecordCore R hQ)

set_option maxHeartbeats 300000 in
open Classical in
/-- **The split data at the type-Q cut** (`CutQSplitData`) from the involution and square laws of the generators
(`hlA2`, `hlX2`), the entries of the fibre (`hVK`, …, `hSK`, `hIK`), the port laws (`hPL`) at the generator `rS`
carrying the sign right on `A` (`hrSA`), the totals (`hPa`), the port laws of the root and the collected blocks at
every tuple of tags (`hXTroot`, `hXTblk`), the vanishing off the live tuples (`hlive`) and the reading of the tags by
the edge and line bits (`huc`, `hup`), at the projectors `cutQPt` and the tags `I.tagIx` of `A`. -/
def cutQSplitDataOf (hμ : I.μ = 2) (hlA2 : ∀ l m, lA l m * lA l m = 1)
    (hlX2 : ∀ b l m, lX b l m * lX b l m = I.readProjL R (.odd b) l m)
    (hVK : ∀ y l m, EntriesIn KR (V y l m))
    (hJK : ∀ (a : Fin (PSig).coupons) (x : Fin (physTables T R).letters) (w : List (Fin (physTables T R).letters)),
      ((x :: w) <:+ (PSig).input a ∨ (x :: w) <:+ (PSig).output a) → ∀ l m : I.J₀,
      EntriesIn KR (I.Rg.J (.letter (PL x)) (ofList PL w) l m) ∧
        EntriesIn KR (I.Rg.J (ofList PL [x]) (ofList PL w) l m) ∧
        EntriesIn KR (I.Rg.map (appInv (F := cutPalB I.toCutPalData) PL [x] w) l m))
    (hUK : ∀ (x : Fin (physTables T R).letters) (l m : I.J₀),
      EntriesIn KR (I.Rg.map ⟨_, mem_unitR_symm (.letter (PL x))⟩ l m) ∧
        EntriesIn KR (I.Rg.map ⟨_, mem_unitR' (.letter (PL x))⟩ l m))
    (hGK : ∀ c h (l m : I.J₀),
      EntriesIn KR (I.Rg.map ⟨gRZ T R I.toCutPalData.Z c h, (gRZ_rRealB I.toCutPalData T R c h).mem⟩ l m))
    (hQK : ∀ x (b c : I.J₀) (v : Fin I.D),
      EntriesIn KR (codeCompOf I.C ⟨I.RQ x, (RQ_rRealB I.toCutPalData x).mem⟩ b c (I.e v)))
    (hSK : ∀ x, I.rqScale x ∈ KR) (hIK : Complex.I ∈ KR)
    (uC : Fin (PSig).coupons → Config I.D → I.J₀ → I.J₀ → Fin 2 × Fin 2) (qL qR : LetterOps (Rg := I.Rg))
    (Ggen : Bool → ∀ x : Fin (physTables T R).letters, Matrix (Fin (pdim PΦ PL x)) (Fin (pdim PΦ PL x)) ℂ)
    (Γ Γc γ : ∀ x : Fin (physTables T R).letters, Fin (pdim PΦ PL x) → ZMod 2)
    (gl : Fin (physTables T R).letters → I.J₀ → ZMod 2) (rS : Fin (physTables T R).letters → Bool)
    (uEt : ∀ G : NonemptyConnectedPublicGraphInput, (Fin (tagCount (PEx G)) → Fin I.D) → RefAtom PSig → I.J₀ →
      I.J₀ → Fin 2 × Fin 2)
    (hPL : CutQPortLaws (I := I.toCutRecordCore) (R := R) (hQ := hQ) (hlA2 := hlA2) (hlX2 := hlX2) (C₀ := I.C)
      (O := cutOpsB I.toCutPalData) (hO := I.hO) (RQℓ := I.toCutPalData.RQl) (hRQℓ := RQl_rRealB I.toCutPalData)
      (RQ := I.RQ) (h_rq := RQ_rRealB I.toCutPalData) (hzero := rReal_zero_cutPalB I.toCutPalData) (e := I.e)
      (qL := qL) (qR := qR) (Ggen := Ggen) (Γc := Γc) (rS := rS) (uEt := uEt))
    (hPa : CutQParLaws (I := I.toCutRecordCore) (R := R) (hQ := hQ) (hlA2 := hlA2) (hlX2 := hlX2) (C₀ := I.C)
      (RQℓ := I.toCutPalData.RQl) (hRQℓ := RQl_rRealB I.toCutPalData) (RQ := I.RQ)
      (h_rq := RQ_rRealB I.toCutPalData) (e := I.e) (Γ := Γ) (Γc := Γc) (γ := γ) (gl := gl))
    (hrSA : rS ((PRo).letter .even) = true)
    (hXTroot : ∀ (z : List (Fin I.D)) (refs : TagRefs) (b c : I.J₀),
      KHolds (hQ.qCoordsQ PRo PσL hlA2 hlX2 HS)
        (fun x t => hQ.qSecQ PRo PσL hlA2 hlX2 HS x t + hQ.qSecA PRo PσL hlA2 hlX2 HS x t) rS
        (fun j i => kronFam PΦ PL
          (inp := fun a : RefAtom PSig => (PSig).input a.1) (out := fun a : RefAtom PSig => (PSig).output a.1)
          (cfgFamily PRo (physRoleOf T R) PΦ PL (ptAt PΦ PL (Pq) z) (ptAt PΦ PL (Pq) z) (FamR z))
          (Fin.castAdd (physTables T R).letters ((PRo).coupon .root), refs) b c
          (embW (liveEmb (fullCoords PΦ PL) (hQ.LiveKG PRo PσL)) _ j)
          (embW (liveEmb (fullCoords PΦ PL) (hQ.LiveKG PRo PσL)) _ i))
        (.out false true 0 0 0))
    (hXTblk : ∀ (w : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀) (z : List (Fin I.D)) (refs : TagRefs) (b c : I.J₀),
      ∀ r ∈ roleRels PRo (uC (Fin.castAdd (physTables T R).letters ((PRo).coupon (.block w)))
        (refConfig (z, z) refs) b c) (.block w),
      KHolds (hQ.qCoordsQ PRo PσL hlA2 hlX2 HS)
        (fun x t => hQ.qSecQ PRo PσL hlA2 hlX2 HS x t + hQ.qSecA PRo PσL hlA2 hlX2 HS x t) rS
        (fun j i => kronFam PΦ PL
          (inp := fun a : RefAtom PSig => (PSig).input a.1) (out := fun a : RefAtom PSig => (PSig).output a.1)
          (cfgFamily PRo (physRoleOf T R) PΦ PL (ptAt PΦ PL (Pq) z) (ptAt PΦ PL (Pq) z) (FamR z))
          (Fin.castAdd (physTables T R).letters ((PRo).coupon (.block w)), refs) b c
          (embW (liveEmb (fullCoords PΦ PL) (hQ.LiveKG PRo PσL)) _ j)
          (embW (liveEmb (fullCoords PΦ PL) (hQ.LiveKG PRo PσL)) _ i)) r)
    (hlive : ∀ (G : NonemptyConnectedPublicGraphInput) (t : Fin (tagCount (PEx G)) → Fin I.D) (a : RefAtom PSig)
      (b c : I.J₀) (j : WordIdx (pdim PΦ PL) ((PSig).output a.1)) (i : WordIdx (pdim PΦ PL) ((PSig).input a.1)),
      (¬ AllLive (fullCoords PΦ PL) (cutQCoordsOf I.toCutRecordCore R hQ hlA2 hlX2).live ((PSig).output a.1) j ∨
        ¬ AllLive (fullCoords PΦ PL) (cutQCoordsOf I.toCutRecordCore R hQ hlA2 hlX2).live ((PSig).input a.1) i) →
        (PFam G t) a b c j i = 0)
    (huc : ∀ (G : NonemptyConnectedPublicGraphInput) (t : Fin (tagCount (PEx G)) → Fin I.D) c (r r' : TagRefs),
      refConfig (List.ofFn t, List.ofFn t) r = refConfig (List.ofFn t, List.ofFn t) r' →
        ∀ b d, uEt G t (c, r) b d = uEt G t (c, r') b d)
    (hup : ∀ (G : NonemptyConnectedPublicGraphInput) (z z' : Fin (tagCount (PEx G)) → Fin I.D)
      (a : RefAtomL PSig (1 + 2 * Lf.period)),
      (∀ p ∈ refPos a, (List.ofFn z).getD p 0 = (List.ofFn z').getD p 0) →
        ∀ b d, uEt G z (forgetL a) b d = uEt G z' (forgetL a) b d)
    (huC : ∀ (G : NonemptyConnectedPublicGraphInput) (t : Fin (tagCount (PEx G)) → Fin I.D) (a : RefAtom PSig)
      (b d : I.J₀), uEt G t a b d = uC a.1 (refConfig (List.ofFn t, List.ofFn t) a.2) b d)
    (hrS : ∀ b, rS ((PRo).letter (.odd b)) = b)
    (hublk : ∀ (w : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀) (τ : Config I.D) (b c : I.J₀),
      (uC (Fin.castAdd (physTables T R).letters ((physRoles T R).coupon (.block w))) τ b c).1 = 0) :
    CutQSplitData I.toCutRecordCore R hQ I.C (cutOpsB I.toCutPalData) I.hO I.toCutPalData.RQl
      (RQl_rRealB I.toCutPalData) I.RQ (RQ_rRealB I.toCutPalData) (rReal_zero_cutPalB I.toCutPalData) I.e where
  hlA2 := hlA2
  hlX2 := hlX2
  tg := I.tagIx ((PRo).letter .even)
  uC := uC
  qL := qL
  qR := qR
  Ggen := Ggen
  Γ := Γ
  Γc := Γc
  γ := γ
  gl := gl
  Pt := Pq
  rS := rS
  uEt := uEt
  hPL := hPL
  hPa := hPa
  hFi := cutQFibLaws_of I R hQ hμ
  hEn := cutQEntryLaws_of I.toCutRecordCore R hQ hVK hJK hUK hGK hQK hSK
  hSe :=
    { hkeepL := fun x v b c hx => cutQ_hkeepL I R hQ x v b c hx
      hkeepR := fun x v b c hx => cutQ_hkeepR I R hQ x v b c hx
      hPtA := fun v p c h => cutQ_hPtA I.toCutRecordCore R hQ v p c h
      hshift := fun x v s hx h => cutQ_hshift I.toCutRecordCore R hQ hμ x v s hx h
      hLD := (cutGaugeTagsQ I.toCutRecordCore R hμ hQ).lines
      hrSA := hrSA
      hXTroot := hXTroot
      hXTblk := hXTblk }
  hlive := hlive
  huc := huc
  hup := hup
  hIK := hIK
  huC := huC
  hrS := hrS
  hublk := hublk
  hPtX := by
    haveI : Nonempty I.Blk := ⟨(I.blkOf (I.tagIx (compiledLetterIdx Lf.period .even) 0)).1⟩
    exact fun b v t h => cutQ_hblkX I.toCutRecordCore R hQ b v t h

end SplitDataOf

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
