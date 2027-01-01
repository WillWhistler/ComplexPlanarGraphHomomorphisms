module

public import SymPlGH.Paper.Section17EntriesQCutRecord
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQTablesC
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQTablesOver

/-!
# Lemma 17.27 for Clifford summands at the cut: the data of the last test at its local matrices

At the tables of type Q at the cut at the sectors read off the configurations (`cutQTablesOfC`), the data of the closed
last test at every face label are the data of its local matrices (`cutQLastLabelData`): they are the data that
`cutQTablesOfC` records for the last test, before they are forgotten up to the value.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17

open SymPlGH.Evaluation.Ordinary.TypedRecord SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry
open SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp SymPlGH.Evaluation.Ordinary.TypedRecord.Strand
open SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs
open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Record
open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity)
open Matrix
open scoped Matrix Kronecker BigOperators

section CutQTablesC

set_option quotPrecheck false in
set_option hygiene false in
local notation "PΦ" => (PlainPalette.fibre (Pp.gauge gg))

set_option quotPrecheck false in
set_option hygiene false in
local notation "PL" => (someL (physLetterT T R))

set_option quotPrecheck false in
set_option hygiene false in
local notation "PRo" => (physRoles T R)

set_option quotPrecheck false in
set_option hygiene false in
local notation "PEx" G => (compiledExprOf (physRoles T R) Lf.toPeriodicLift.period_pos physCollect (physCode G))

set_option quotPrecheck false in
set_option hygiene false in
local notation "PFam" G:max t:max =>
  (physKFam T R F Pp gg (CodeFibre.gauge Pp gg C₀) O hO.gauge RQℓ hRQℓ RQℓ hRQℓ gR hgR hzero RQ h_rq e G t)

set_option quotPrecheck false in
set_option hygiene false in
local notation "PSig" => (withReaders (physTables T R).signature)

set_option quotPrecheck false in
set_option hygiene false in
local notation "PFL" G:max t:max =>
  (liveFam (fullCoords (PlainPalette.fibre (Pp.gauge gg)) (someL (physLetterT T R))) C.live
    (inp := fun a : RefAtom (withReaders (physTables T R).signature) =>
      (withReaders (physTables T R).signature).input a.1)
    (out := fun a => (withReaders (physTables T R).signature).output a.1)
    (physKFam T R F Pp gg (CodeFibre.gauge Pp gg C₀) O hO.gauge RQℓ hRQℓ RQℓ hRQℓ gR hgR hzero RQ h_rq e G t))

set_option quotPrecheck false in
set_option hygiene false in
local notation "SqG" G:max t:max =>
  (qSplitAtomsC PRo rS C.Cq hμ hA hXo hL (physRoleOf T R) (physRoles_coupon_roleOf T R) sec hsec0 (offK G) Q.εC
    (fun _ => Q.εOf) (fun t => PFL G t) (uEt G) Q.secA (fun _ => Q.hsecA) (Q.hXT G) (hpar G) (Q.hεC G) t)

set_option quotPrecheck false in
set_option hygiene false in
local notation "QBfG" G:max =>
  (qBfQ PRo R.L.complexEmbedding C.spS (C.Q.W₀ C.crd) (fun t => SqG G t))

set_option quotPrecheck false in
set_option hygiene false in
local notation "NbC" => (cutQNb T R F Pp gg C)

set_option quotPrecheck false in
set_option hygiene false in
local notation "CupEC" => (fun (y : CompiledLetter Lf.period) (l m : J₀) (g : Fin 2) =>
  qRelCupε PRo (sOf_dualL PRo) C.Cq.μx C.spS C.crd (K := R.L.K) rdS C.εS y l m g)

set_option quotPrecheck false in
set_option hygiene false in
local notation "PGr" G => (compiledGroupsOf Lf.toPeriodicLift.period_pos (physRoles T R).words physCollect (physCode G))

set_option quotPrecheck false in
set_option hygiene false in
local notation "FIT" G:max => (compiledGroupsOf_run_of_correct (PRo).words Lf.toPeriodicLift.period_pos physCollect
  (physCollect_perm T R) (recordTreeCode_correct mapContourProgram G) legsOne_fst_all)

set_option quotPrecheck false in
set_option hygiene false in
local notation "DEC" G:max eb:max => (decorateL (compiledRefsL PRo (stdConfig (PRo).words) (PGr G))
  (compiledReaderRefsL PRo (stdConfig (PRo).words) (PGr G)) (prefixExpr PRo eb) 0 0)

set_option quotPrecheck false in
set_option hygiene false in
local notation "SQ" => (cutQSplitOfPhaseC T R F Pp gg C₀ O hO RQℓ hRQℓ RQ h_rq gR hgR hzero e tagTr lineR C sec rS hμ hA
  hXo hL hsec0 offK uEt hpar hlive hfib hΨc huc hΨp hup hIK hK Q.εC Q.εOf Q.secA Q.hsecA Q.hXT Q.hεC)

set_option quotPrecheck false in
set_option hygiene false in
local notation "QCupS" =>
  (qRelCupS (physRoles T R) (sOf_dualL (physRoles T R)) C.Cq.μx C.spS C.crd (K := R.L.K) C.εS)

set_option quotPrecheck false in
set_option hygiene false in
local notation "IdxC" a:max b:max x:max o:max => (qIdxCode tagTr lineR (E := fun _ => Unit) (fun _ _ => ())
  (cupSecC PRo εCup) (List.ofFn a, List.ofFn b) x o)

set_option quotPrecheck false in
set_option hygiene false in
local notation "LabC" G:max a:max b:max x:max ocOf:max hi:max ho:max ex:max mat:max hm:max hg:max hR:max hH:max =>
  (cutQLabelDataC T R F Pp gg C₀ O hO RQℓ hRQℓ RQ h_rq gR hgR hzero e tagTr lineR C sec rS hμ hA hXo hL hsec0 offK uEt
    hpar Q offK₀ hoffK uC huC εCup rdS hW hdual h0 hσc hRI hrS G codeLetter par Tab tabQ
    (qAtomQC qT) a b x ocOf hi ho ex mat hm hg hR hH)


variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable (F : Alphabet (PLetter Lf.period))
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {line neutral evenSort : PLetter Lf.period → Prop}
  {reader : ∀ W : Word (PLetter Lf.period), Set (Mat F.dim W W)}
  {Rg : RegularFibre F J₀} (Pp : PlainPalette Rg line neutral evenSort reader) (gg : FibreGauge Rg)
  {Dp : ℕ} (C₀ : CodeFibre Pp.fibre Dp) (O : CodeOps F) (hO : OpsLiteral C₀ O)
  (RQℓ : ∀ x : Fin (physTables T R).letters, Mat F.dim (.letter (someL (physLetterT T R) x))
    (.tensor codeLetter (.letter (someL (physLetterT T R) x))))
  (hRQℓ : ∀ x, RReal (F := F) (RQℓ x))
  (RQ : ∀ x : Fin (physTables T R).letters, Mat F.dim (.letter (someL (physLetterT T R) x))
    (.tensor codeLetter (.letter (someL (physLetterT T R) x))))
  (h_rq : ∀ x, RReal (F := F) (RQ x))
  (gR : ∀ c : Fin (physTables T R).signature.coupons, RoleParity (physRoleOf T R c) →
    Mat F.dim (ofList (someL (physLetterT T R)) ((physTables T R).signature.input c))
      (ofList (someL (physLetterT T R)) ((physTables T R).signature.output c)))
  (hgR : ∀ c h, RReal (F := F) (gR c h))
  (hzero : ∀ X Y : Word (PLetter Lf.period), RReal (F := F) (0 : Mat F.dim X Y))
  {D : ℕ} [NeZero D] (e : Fin D ≃ Fin Dp)

variable (LB : LetterBends PRo F (physLetterT T R))
  {Gl : Type} [CommGroup Gl] [DecidableEq Gl] (tagTr : Fin D → Gl) [MulAction Gl J₀]
  (lineR : LineLetter Lf.period → Equiv.Perm J₀)

attribute [local instance] CutQCoords.dec CutQCoords.grp CutQCoords.deq CutQCoords.nz

variable {LB} (C : CutQCoords T R F Pp gg LB (D := D))

variable (sec : ∀ x, Fin (C.Cq.dim₀ x) → Fin 2) (rS : Fin (physTables T R).letters → Bool)
  (hμ : ∀ x, C.Cq.μx x = 1 ∨ C.Cq.μx x = 2) (hA : C.Cq.μx ((PRo).letter .even) = 2)
  (hXo : ∀ o, C.Cq.μx ((PRo).letter (.odd o)) = 2) (hL : ∀ r b, C.Cq.μx ((PRo).letter (.line r b)) = 1)
  (hsec0 : ∀ x t, ¬ QIsX PRo x → sec x t = 0)
  (offK : NonemptyConnectedPublicGraphInput → Fin (PSig).coupons → J₀ → J₀ → Fin 2)
  (uEt : ∀ G : NonemptyConnectedPublicGraphInput, (Fin (tagCount (PEx G)) → Fin D) → RefAtom PSig → J₀ → J₀ →
    Fin 2 × Fin 2)
  (hpar : ∀ (G : NonemptyConnectedPublicGraphInput) (t : Fin (tagCount (PEx G)) → Fin D) (a : RefAtom PSig)
    (b c : J₀)
    (j : WordIdx C.Cq.dim₀ ((PSig).output a.1)) (i : WordIdx C.Cq.dim₀ ((PSig).input a.1))
    (y : WordIdx C.Cq.μx ((PSig).output a.1) × WordIdx C.Cq.μx ((PSig).input a.1)),
    bitBlk C.Cq.sp ((PFL G t) a b c) j i y.1 y.2 ≠ 0 →
      bitSum ((PSig).output a.1) ((PSig).input a.1) y = offK G a.1 b c)
  (hlive : ∀ (G : NonemptyConnectedPublicGraphInput) (t : Fin (tagCount (PEx G)) → Fin D) (a : RefAtom PSig)
    (b c : J₀) (j : WordIdx (pdim PΦ PL) ((PSig).output a.1)) (i : WordIdx (pdim PΦ PL) ((PSig).input a.1)),
    (¬ AllLive (fullCoords PΦ PL) C.live ((PSig).output a.1) j ∨
      ¬ AllLive (fullCoords PΦ PL) C.live ((PSig).input a.1) i) → (PFam G t) a b c j i = 0)
  (hfib : ∀ (G : NonemptyConnectedPublicGraphInput) (t : Fin (tagCount (PEx G)) → Fin D) (a : RefAtom PSig)
    (p : Path J₀ ((PSig).input a.1)) (q : Path J₀ ((PSig).output a.1)),
    q 0 = p 0 → q (Fin.last _) = p (Fin.last _) →
    fibreLawP lineR (tagSteps tagTr) PRo (physRoleOf T R) (List.ofFn t, List.ofFn t) a p ≠ some q →
    fibreBlkK (fullCoords PΦ PL) (PFam G t) a p q = 0)
  (hΨc : ∀ (G : NonemptyConnectedPublicGraphInput) (t : Fin (tagCount (PEx G)) → Fin D) c (r r' : TagRefs),
    refConfig (List.ofFn t, List.ofFn t) r = refConfig (List.ofFn t, List.ofFn t) r' →
      (PFam G t) (c, r) = (PFam G t) (c, r'))
  (huc : ∀ (G : NonemptyConnectedPublicGraphInput) (t : Fin (tagCount (PEx G)) → Fin D) c (r r' : TagRefs),
    refConfig (List.ofFn t, List.ofFn t) r = refConfig (List.ofFn t, List.ofFn t) r' →
      ∀ b d, uEt G t (c, r) b d = uEt G t (c, r') b d)
  (hΨp : ∀ (G : NonemptyConnectedPublicGraphInput) (z z' : Fin (tagCount (PEx G)) → Fin D)
    (a : RefAtomL PSig (1 + 2 * Lf.period)),
    (∀ p ∈ refPos a, (List.ofFn z).getD p 0 = (List.ofFn z').getD p 0) →
      (PFam G z) (forgetL a) = (PFam G z') (forgetL a))
  (hup : ∀ (G : NonemptyConnectedPublicGraphInput) (z z' : Fin (tagCount (PEx G)) → Fin D)
    (a : RefAtomL PSig (1 + 2 * Lf.period)),
    (∀ p ∈ refPos a, (List.ofFn z).getD p 0 = (List.ofFn z').getD p 0) →
      ∀ b d, uEt G z (forgetL a) b d = uEt G z' (forgetL a) b d)
  (hIK : Complex.I ∈ RingHom.fieldRange R.L.complexEmbedding)
  (hK : ∀ (G : NonemptyConnectedPublicGraphInput) (t : Fin (tagCount (PEx G)) → Fin D) (a : RefAtom PSig)
    (b c : J₀)
    (j : WordIdx (pdim PΦ PL) ((PSig).output a.1)) (i : WordIdx (pdim PΦ PL) ((PSig).input a.1)),
    (PFam G t) a b c j i ∈ R.L.complexEmbedding.range)


open Classical

variable (Q : CutQEpsSplit (T := T) (R := R) (F := F) (Pp := Pp) (gg := gg) (C₀ := C₀) (O := O) (hO := hO)
  (RQℓ := RQℓ) (hRQℓ := hRQℓ) (RQ := RQ) (h_rq := h_rq) (gR := gR) (hgR := hgR) (hzero := hzero) (e := e) (C := C)
  (sec := sec) (rS := rS) (uEt := uEt))
  (offK₀ : Fin (PSig).coupons → J₀ → J₀ → Fin 2)
  (hoffK : ∀ G, offK G = offK₀)
  (uC : Fin (PSig).coupons → Config D → J₀ → J₀ → Fin 2 × Fin 2)
  (huC : ∀ G t (a : RefAtom PSig) b d, uEt G t a b d = uC a.1 (refConfig (List.ofFn t, List.ofFn t) a.2) b d)
  (εCup : ∀ a' : Fin (physTables T R).letters, Config D → J₀ → LabVal D (1 + 2 * Lf.period) →
    LabVal D (1 + 2 * Lf.period) → SecW PRo [qDualLetter PRo a', a'] [])
  (rdS : ∀ y, Fin (C.sd ^ sOf PRo y) → Fin 2)
  (hW : ∀ x l l' c t, C.Q.W₀ C.crd x l l' c t ≠ 0 → rdS x c = sec x t)
  (hdual : ∀ x c, rdS ((PRo).letter (CompiledLetter.dualL x)) (relPartner PRo (sOf_dualL PRo) C.crd x c) =
    rdS ((PRo).letter x) c)
  (h0 : ∀ y c, ¬ QIsX PRo y → rdS y c = 0)
  (hσc : ∀ z, R.L.complexEmbedding (R.σ z) = star (R.L.complexEmbedding z))
  (hRI : R.L.complexEmbedding (R.f Complex.I) = Complex.I)
  (hrS : ∀ b, rS ((PRo).letter (.odd b)) = b)


variable {m Rq : ℕ} [NeZero Rq] (codeLetter : Fin m → Fin 4 → Fin m) (par : Fin C.sd → ZMod 2)
  (Tab : Fin m → Matrix (Fin C.sd) (Fin C.sd) R.L.K)
  (qT : Bool × Fin ((PSig).coupons + (physTables T R).letters) → List (LocalEntry m Rq × Bool))
  (tabQ : Program (Fin (Fintype.card J₀) × (Fin Rq × Fin ((PSig).coupons + (physTables T R).letters) ×
        ConfigL D (1 + 2 * Lf.period)))
      (Fin m × ZMod 2) (cellLAtBits Rq ((PSig).coupons + (physTables T R).letters) D (1 + 2 * Lf.period)
        (Fintype.card J₀))
      (prodBitEncoding (finBitEncoding m) zBits))
  (hs : ∀ x, 0 < sOf PRo x)
  (Good : QCode (PSig).coupons (physTables T R).letters (1 + 2 * Lf.period) → Prop)
  (hGoodK : ∀ (b : Bool) (k : Fin (PSig).coupons) (rs : TagRefsL (1 + 2 * Lf.period)),
    CodeGood (T := physTables T R) (N := Lf.period) (b, Fin.castAdd (physTables T R).letters k, rs) →
      SortReaders PRo (Fin.castAdd (physTables T R).letters k, rs) →
        Good (b, Fin.castAdd (physTables T R).letters k, rs))
  (hGoodCmp : ∀ (Lx Ux : List (CompiledLetter Lf.period × LabRef (1 + 2 * Lf.period)))
    (r : List (CompiledLetter Lf.period))
    (P : RefExprL PSig (1 + 2 * Lf.period) [] ((Lx.map Prod.fst ++ Ux.map Prod.fst ++ r).map (PRo).letter)),
    ∀ o ∈ PExpr.atoms (qCmpExpr PRo Lx Ux r P), CodeGood (T := physTables T R) (N := Lf.period) o →
      SortReaders PRo o.2 → Good o)
  (hHcode : ∀ (z : List (Fin D) × List (Fin D)) (j : Fin (Fintype.card J₀))
    (o : QCode (PSig).coupons (physTables T R).letters (1 + 2 * Lf.period)), Good o →
    ∀ (c : Fin 4), ∀ tb ∈ qAtomQC qT o,
      MoveHomog par (codeMove Tab (qCodeInst (instantiateRefL (tabOfProgramAt tabQ j) z) codeLetter [c]
        (tb.1, (tb.2, 0)))))


set_option maxHeartbeats 100000000 in
include hoffK huC hW hdual h0 hσc hRI hrS hGoodK hHcode in
open Classical in
/-- **The data of the closed last test at a face label at its local matrices**, at the tables of type Q at the cut
(those that `cutQTablesOfC` records for the last test). -/
def cutQLastLabelData
    (hRcode : ∀ (G : NonemptyConnectedPublicGraphInput) (a b : Fin (tagCount (PEx G)) → Fin D) (x : J₀),
      AtomForm (inp := fun ow : {o // Good o} × ZMod 4 => qInpQ PRo ow.1.1) (out := fun ow => qOutQ PRo ow.1.1) par
        (sOf PRo)
        (fun ow => ∑ τ, qWeight (sqrtNegOne R.f) ow.2 τ •
          qM₀CE PRo (physRoleOf T R) tagTr lineR (E := fun _ => Unit) R.σ (sOf PRo)
            (fun t pa => qM₀TableK (C.Q.W₀ C.crd) R.L.complexEmbedding (SqG G t) pa.1)
            (fun y l m g τ => qRelM₀ε PRo (sOf_dualL PRo) C.crd (K := R.L.K) rdS C.εS y l m g τ) a b x
            ⟨ow.1.1, IdxC a b x ow.1.1⟩ τ)
        (qAtomProg (fun o : {o // Good o} => qAtomQC qT o.1)
          (instantiateRefL (tabOfProgramAt tabQ (Fintype.equivFin J₀ x)) (List.ofFn a, List.ofFn b)) codeLetter Tab))
    (G : NonemptyConnectedPublicGraphInput)
    (eb : Expr (physTables T R).signature ([CompiledLetter.even].map (PRo).letter)
      (([] : List (CompiledLetter Lf.period)).map (PRo).letter))
    (hb : buildLayers PRo [.even] ((PGr G).flatMap (Group.layers (PRo).words)) = some ⟨[], eb⟩)
    (a : Fin (tagCount (PEx G)) → Fin D) (x : J₀) :
    QLabelData (NbC) codeLetter R.L par Tab tabQ (sOf PRo)
      (fun c => qAtomQC qT ((false, qLiftAtom c) : QCode _ (physTables T R).letters _)) (fun c => (false, qLiftAtom c))
      (qTabQ (tagSteps tagTr) (codeTrOf lineR) (cutQCellFC T R F Pp gg tagTr lineR C rS offK₀ uC εCup Q.εC) x
        (List.ofFn a, List.ofFn a))
      (qOffAt (cutQOffQC T R F Pp gg tagTr lineR C rS uC Q.εC) (Fintype.equivFin J₀ x) (List.ofFn a, List.ofFn a))
      (qPinAt (cutQPinQC T R tagTr lineR uC Q.εC) (Fintype.equivFin J₀ x) (List.ofFn a, List.ofFn a))
      (fun o => qChiK PRo (NbC) o.1 o.2.1) (sqrtNegOne R.f) (Fintype.equivFin J₀ x) (List.ofFn a, List.ofFn a)
      (DEC G eb) (qRefMat PRo (physRoleOf T R) tagTr lineR (List.ofFn a, List.ofFn a) ((QBfG G) a) ((SQ).hsupp G a) x) :=
    (LabC G a a x (fun c => (false, qLiftAtom c)) (qLiftOc_inp PRo) (qLiftOc_out PRo) (DEC G eb) _
      (fun c => (heq_qMatU_lift PRo (physRoleOf T R) tagTr lineR (QBfG G) ((SQ).hsupp G) R.σ (QCupS) a x c).trans
        (heq_of_eq (qMatUE_coupon PRo (physRoleOf T R) tagTr lineR (E := fun _ => Unit)
          (fun t pa => (QBfG G) t pa.1) (CupEC) R.σ (QBfG G) ((SQ).hsupp G) (fun _ _ => rfl) (QCupS) a a x _ _ _
          _).symm))
      (fun o => codeGood_liftAtoms _ (refsGood_prefixExpr PRo (PGr G) (PGr G).length eb
        (by rw [List.take_length]; exact hb)) o.1 o.2)
      (by
        have h := atomForm_comapC (hRcode G a a x)
          (fun aw : AtomsOf (decorateL (compiledRefsL PRo (stdConfig (PRo).words) (PGr G))
              (compiledReaderRefsL PRo (stdConfig (PRo).words) (PGr G)) (prefixExpr PRo eb) 0 0) × ZMod 4 =>
            ((⟨(false, qLiftAtom aw.1.1), hGoodK _ _ _ (codeGood_liftAtoms _
              (refsGood_prefixExpr PRo (PGr G) (PGr G).length eb (by rw [List.take_length]; exact hb))
              aw.1.1 aw.1.2) (sortReaders_liftAtoms PRo _ (readerSort_prefixExpr PRo (PGr G) (FIT G)
                (PGr G).length eb (by rw [List.take_length]; exact hb)) aw.1.1 aw.1.2)⟩ : {o // Good o}), aw.2))
        exact h)
      (fun o c tb htb => hHcode _ _ (false, qLiftAtom o.1) (hGoodK _ _ _ (codeGood_liftAtoms _
        (refsGood_prefixExpr PRo (PGr G) (PGr G).length eb (by rw [List.take_length]; exact hb)) o.1 o.2)
        (sortReaders_liftAtoms PRo _ (readerSort_prefixExpr PRo (PGr G) (FIT G) (PGr G).length eb
          (by rw [List.take_length]; exact hb)) o.1 o.2)) c tb htb))

end CutQTablesC

section Over

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq
attribute [local instance] CutRecordCore.fJ CutRecordCore.dJ CutRecordCore.fGy CutRecordCore.dGy
attribute [local instance] CutRecordCore.gG CutRecordCore.fG CutRecordCore.dG CutRecordCore.aG
attribute [local instance] CutRecordCore.fBlk CutRecordCore.dBlk CutRecordCore.nB CutRecordCore.nD
attribute [local instance] CutQCoords.dec CutQCoords.grp CutQCoords.deq CutQCoords.nz


without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "PRo" => (physRoles T R)

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "PσL" => (physLetterT T R)

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "PL" => (someL (physLetterT T R))

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "PSig" => (withReaders (physTables T R).signature)

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "BF" => (cutPalB I.toCutPalData)

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "HQ" => G.gauge.toCutGaugeQ

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "GG" => (FibreGauge.ofLetters I.Rg G.V G.gauge.unitary)

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "PΦ" => (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg G.V G.gauge.unitary)))

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "HS" => ((compiledLetterIdx Lf.period).symm.injective : Function.Injective (physLetterT T R))

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "PEx" G' => (compiledExprOf (physRoles T R) Lf.toPeriodicLift.period_pos physCollect (physCode G'))

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "PGr" G' =>
  (compiledGroupsOf Lf.toPeriodicLift.period_pos (physRoles T R).words physCollect (physCode G'))

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "CC" => (CutQSplitData.coords d)

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "QSQ" => ((HQ).qSecQ PRo PσL d.hlA2 d.hlX2 HS)

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "QSA" => ((HQ).qSecA PRo PσL d.hlA2 d.hlX2 HS)

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "RdF" => (fun (x : Fin (physTables T R).letters) (v : Fin I.D) (b c : I.J₀) =>
  codeCompOf (CodeFibre.gauge I.Pp GG I.C) ⟨I.RQ x, (RQ_rRealB I.toCutPalData x).mem⟩ b c (I.e v))

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "FamR" => (physFam T R (cutPalB I.toCutPalData) (gRZ T R I.toCutPalData.Z)
  (gRZ_rRealB I.toCutPalData T R) PΦ RdF)

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "QBfG" G':max =>
  (qBfQ PRo R.L.complexEmbedding (CC).spS ((CC).Q.W₀ (CC).crd) ((CutQSplitData.split d).Sq G'))

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "IdxC" εCup:max a:max b:max x:max o:max => (qIdxCode I.tagTr I.lineR (E := fun _ => Unit)
  (fun _ _ => ()) (cupSecC PRo εCup) (List.ofFn a, List.ofFn b) x o)

without_info_trees
variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀} (I : CutRecordInputs T) (hμ : I.μ = 2)
  {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (G : CutQGauge I hμ R)


without_info_trees
variable {I hμ R G} (d : CutQSplitDataG I hμ R G)

set_option maxHeartbeats 100000000 in
open Classical in
/-- **The data of the closed last test at its local matrices at the tables of type Q over split data**
(`cutQLastLabelData` at the arguments of `cutQTablesAt`). -/
def cutQLastLabelDataAt (hRI : R.L.complexEmbedding (R.f Complex.I) = Complex.I) (Rd : CutQCupSecsAt d)
    (Ec : CutQCupSectorsAt d) (Tf : CutQTFrameAt d Rd.rdS Ec.εCup) :=
  cutQLastLabelData (T := T) (R := R) (F := BF) (Pp := I.Pp) (gg := GG) (C₀ := I.C) (O := cutOpsB I.toCutPalData)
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
    (qT := Tf.qT) (tabQ := Tf.tabQ) (Good := Tf.Good)
    (hGoodK := Tf.hGoodK) (hHcode := Tf.hHcode) Tf.hRcode

end Over

end SymPlGH.Paper.Section17
