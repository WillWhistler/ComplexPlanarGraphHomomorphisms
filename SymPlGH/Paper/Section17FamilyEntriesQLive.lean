module

public import SymPlGH.Paper.Section17FamilySchemeQLivePin

/-!
# Lemmas 17.24 and 17.27 at the cut on Clifford summands, live coordinates

The face entries of type Q of the physical record tables at the cut (`physFaceEntriesQ`) have the scheme of the
section and carry the data of the proof of Lemma 17.27 for Clifford summands (`exists_familyEntries_cutQ`).

Each statement reads the face entries at the diagram of Lemma 17.22 (`DiagramPin`, with `DiagramPinRef` or
`DiagramPinQ`), and the same face entries carry the data of the proof of Lemma 17.27.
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

section CutAssemblyQLive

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

set_option hygiene false in
local notation "PΦ" => (PlainPalette.fibre (Pp.gauge gg))

set_option hygiene false in
local notation "PC" => (CodeFibre.gauge Pp gg C₀)

set_option hygiene false in
local notation "PL" => (someL (physLetterT T R))

set_option hygiene false in
local notation "PRo" => (physRoles T R)

set_option hygiene false in
local notation "RdF" =>
  (fun (x : Fin (physTables T R).letters) (v : Fin D) (b c : J₀) =>
    codeCompOf (CodeFibre.gauge Pp gg C₀) ⟨RQ x, (h_rq x).mem⟩ b c (e v))

set_option hygiene false in
local notation "PKG" =>
  (physKindG T R F (PlainPalette.fibre (Pp.gauge gg)) (CodeFibre.gauge Pp gg C₀) O RQℓ hRQℓ RQℓ hRQℓ gR hgR hzero RQ
    h_rq hO.gauge)

set_option hygiene false in
local notation "PGr" G => (compiledGroupsOf Lf.toPeriodicLift.period_pos (physRoles T R).words physCollect (physCode G))

set_option hygiene false in
local notation "PEx" G => (compiledExprOf (physRoles T R) Lf.toPeriodicLift.period_pos physCollect (physCode G))

set_option hygiene false in
local notation "PFam" t =>
  (physKFam T R F Pp gg (CodeFibre.gauge Pp gg C₀) O hO.gauge RQℓ hRQℓ RQℓ hRQℓ gR hgR hzero RQ h_rq e _ t)

variable (LB : LetterBends PRo F (physLetterT T R))
  {Gl : Type} [CommGroup Gl] [DecidableEq Gl] (tagTr : Fin D → Gl) [MulAction Gl J₀]
  (lineR : LineLetter Lf.period → Equiv.Perm J₀)

attribute [local instance] CutQCoords.dec CutQCoords.grp CutQCoords.deq CutQCoords.nz

variable {LB} (C : CutQCoords T R F Pp gg LB (D := D))

set_option hygiene false in
local notation "QBs" G =>
  (qBfQ (physRoles T R) R.L.complexEmbedding C.spS (C.Q.W₀ C.crd) (Sq G))

variable {C} (S : CutQSplit T R F Pp gg C₀ O hO RQℓ hRQℓ RQ h_rq gR hgR hzero e tagTr lineR C)

set_option hygiene false in
local notation "QBf" G =>
  (qBfQ (physRoles T R) R.L.complexEmbedding C.spS (C.Q.W₀ C.crd) (S.Sq G))

set_option hygiene false in
local notation "QCup" =>
  (qRelCupS (physRoles T R) (sOf_dualL (physRoles T R)) C.Cq.μx C.spS C.crd (K := R.L.K) C.εS)

attribute [local instance] CutQTables.nzR CutQTables.nzT

variable {S}

set_option maxHeartbeats 100000000 in
/-- **Lemmas 17.24 and 17.27 at the cut on Clifford summands**: the face entries of type Q have the scheme of the
section and the data of the proof of Lemma 17.27. -/
theorem exists_familyEntries_cutQ
    (Tb : CutQTables T R F Pp gg C₀ O hO RQℓ hRQℓ RQ h_rq gR hgR hzero e tagTr lineR S) (x₀ : J₀)
    (finite : ∀ X Y : Word (PLetter Lf.period),
      (projectiveRay ℂ '' Set.range (F.read' : Diagram F.Gen X Y → _)).Finite)
    (hL₀ : LoopAverage C₀ x₀)
    -- the data of the closed last test at every face label at its local matrices, and the kinds of the entries
    (Dt : ∀ G, ∀ (eb : Expr (physTables T R).signature ([CompiledLetter.even].map (PRo).letter)
      (([] : List (CompiledLetter Lf.period)).map (PRo).letter)),
      buildLayers PRo [.even] ((PGr G).flatMap (Group.layers (PRo).words)) = some ⟨[], eb⟩ →
      ∀ (a : Fin (tagCount (PEx G)) → Fin D) (x : J₀), QLabelData Tb.nb Tb.codeLetter R.L Tb.par Tb.Tab Tb.tabQ Tb.s
        (fun c => qAtomQC Tb.qT ((false, qLiftAtom c) : QCode _ (physTables T R).letters _))
        (fun c => (false, qLiftAtom c))
        (qTabQ (tagSteps tagTr) (codeTrOf lineR) Tb.qCellF x (List.ofFn a, List.ofFn a))
          (qOffAt Tb.offQ (Fintype.equivFin J₀ x) (List.ofFn a, List.ofFn a))
          (qPinAt Tb.pinQ (Fintype.equivFin J₀ x) (List.ofFn a, List.ofFn a))
        (fun o => Tb.χK o.1 o.2.1) Tb.ιq (Fintype.equivFin J₀ x) (List.ofFn a, List.ofFn a)
        (decorateL (compiledRefsL PRo (stdConfig (PRo).words) (PGr G))
          (compiledReaderRefsL PRo (stdConfig (PRo).words) (PGr G)) (prefixExpr PRo eb) 0 0)
        (qRefMat PRo (physRoleOf T R) tagTr lineR (List.ofFn a, List.ofFn a) ((QBf G) a) (S.hsupp G a) x))
    (hcaps : ∀ o, SymPlGH.Paper.Section17Slots.KindsCapsFirst (fun tb : LocalEntry Tb.mq Tb.Rq × Bool => tb.1.1.1)
      (Tb.qT o))
    -- the support controls absorb the controlled projectors, and their laws at the collected blocks
    (hAbsQ : ∀ (x : Fin (physTables T R).letters) (v : Fin D) (b c : J₀), IsSortT PRo x →
      codeCompOf C₀ ⟨RQℓ x, (hRQℓ x).mem⟩ b c (e v) * codeCompOf C₀ ⟨RQ x, (h_rq x).mem⟩ b c (e v) =
          codeCompOf C₀ ⟨RQ x, (h_rq x).mem⟩ b c (e v) ∧
        codeCompOf C₀ ⟨RQ x, (h_rq x).mem⟩ b c (e v) * codeCompOf C₀ ⟨RQℓ x, (hRQℓ x).mem⟩ b c (e v) =
          codeCompOf C₀ ⟨RQ x, (h_rq x).mem⟩ b c (e v))
    (hBlk : ∀ bw : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀,
      PhysLegLaw T R F O RQℓ gR ((PRo).coupon (.block bw)) 0 ((PRo).words bw).length)
    -- the complex value identity of the fibre tables
    (h4C : ∀ G, R.L.complexEmbedding (physScalar T R G) *
        Expr.value (pdim PΦ PL)
          (recMat PΦ (physLetterT T R)
            (couponGen (physLetterT T R) (fun c => RoleParity (physRoleOf T R c)) gR fun c h => (hgR c h).mem)
            (rootScale J₀ PRo))
          (PEx G) () () =
      R.L.complexEmbedding (R.ι (value P G.val.val)))
    -- algebraic entries covered by the section of `R`, with the identities of the fibre tables
    (w : TableCoord (physTables T R).signature (pdim PΦ PL) D → ℂ)
    (hf : ∀ s, R.L.complexEmbedding (R.f (w s)) = w s) (hw : ∀ a, ∑ i, vecTag w a i = 1)
    (htrans10 : ∀ (E : Expr (physTables T R).signature [] []) {d : ℕ} (t : Fin (tagCount E) → Fin d) (c : ℂ),
      IsAlgebraic ℚ c →
      tupleTagged E (fun ℓ => taggedValue (fun _ => D) (pdim PΦ PL)
        (recMat PΦ (physLetterT T R)
          (couponGen (physLetterT T R) (fun c => RoleParity (physRoleOf T R c)) gR fun c h => (hgR c h).mem)
          (rootScale J₀ PRo)) (recTag PΦ (physLetterT T R) RdF) E ℓ () ()) t = c →
      tupleTagged E (fun ℓ => taggedValue (fun _ => D) (pdim PΦ PL) (vecMat w) (vecTag w) E ℓ () ()) t = c)
    (htrans4 : ∀ (E : Expr (physTables T R).signature [] []) (c₁ c₂ : ℂ), IsAlgebraic ℚ c₁ → IsAlgebraic ℚ c₂ →
      c₁ * Expr.value (pdim PΦ PL)
        (recMat PΦ (physLetterT T R)
          (couponGen (physLetterT T R) (fun c => RoleParity (physRoleOf T R c)) gR fun c h => (hgR c h).mem)
          (rootScale J₀ PRo)) E () () = c₂ →
      c₁ * Expr.value (pdim PΦ PL) (vecMat w) E () () = c₂)
    (hLall₀ : SymPlGH.Paper.Section17.LoopAverageAll C₀) :
    ∃ E : FaceEntries P, FamilyScheme E ∧ DiagramPin T R E ∧ DiagramPinQ T R E ∧ Nonempty (EntriesInternalsQ E) := by
  have hAbs : ∀ (x : Fin (physTables T R).letters) (v : Fin D) (b c : J₀), IsSortT PRo x →
      codeCompOf PC ⟨RQℓ x, (hRQℓ x).mem⟩ b c (e v) * RdF x v b c = RdF x v b c ∧
        RdF x v b c * codeCompOf PC ⟨RQℓ x, (hRQℓ x).mem⟩ b c (e v) = RdF x v b c := fun x v b c hx => by
    show codeCompOf PC ⟨RQℓ x, (hRQℓ x).mem⟩ b c (e v) * codeCompOf PC ⟨RQ x, (h_rq x).mem⟩ b c (e v) =
        codeCompOf PC ⟨RQ x, (h_rq x).mem⟩ b c (e v) ∧
      codeCompOf PC ⟨RQ x, (h_rq x).mem⟩ b c (e v) * codeCompOf PC ⟨RQℓ x, (hRQℓ x).mem⟩ b c (e v) =
        codeCompOf PC ⟨RQ x, (h_rq x).mem⟩ b c (e v)
    rw [codeCompOf_gauge, codeCompOf_gauge]
    exact conj_absorb (gg.U (.letter (PL x)) b c) (codeCompOf C₀ ⟨RQℓ x, (hRQℓ x).mem⟩ b c (e v))
      (codeCompOf C₀ ⟨RQ x, (h_rq x).mem⟩ b c (e v)) (gg.U_unitary _ b c).1 (hAbsQ x v b c hx).1 (hAbsQ x v b c hx).2
  exact ⟨physFaceEntriesQ T R F Pp gg PC O hO.gauge RQℓ hRQℓ RQℓ hRQℓ gR hgR hzero RdF RQ h_rq e C.Q C.crd C.spS S.Sq
    S.hcov S.hcovB S.hlive LB tagTr lineR Tb.codeLetter Tb.par Tb.Tab Tb.s Tb.nb Tb.hs Tb.hsdT Tb.qT Tb.tabQ Tb.qCellF
    Tb.offQ Tb.pinQ Tb.χK Tb.ιq Tb.hι x₀ (loopAverage_gauge F Pp gg C₀ hL₀) finite (fun _ _ _ _ => rfl) hAbs hAbs hBlk
    C.cupW C.cupW_unit C.hform C.εS C.hwS C.hdualF C.hbits S.hsupp S.hBflag S.hMo Tb.DtC Tb.DtT Tb.DtL (fun G eb hb a x =>
      QLabelData.toV _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Dt G eb hb a x)) h4C w hf
    hw htrans10 htrans4,
    ⟨_, _, _, inferInstance, inferInstance, _, _, _, _, _, _, PC, O, hO.gauge, e, x₀, finite, rfl,
    loopAverage_gauge F Pp gg C₀ hL₀, SymPlGH.Paper.Section17.loopAverageAll_gauge Pp gg C₀ hLall₀,
    Or.inr (cliffordRowTests_physFaceEntriesQ T R F Pp gg PC O hO.gauge RQℓ hRQℓ RQℓ hRQℓ gR hgR hzero RdF RQ h_rq e C.Q C.crd C.spS S.Sq
    S.hcov S.hcovB S.hlive LB tagTr lineR Tb.codeLetter Tb.par Tb.Tab Tb.s Tb.nb Tb.hs Tb.hsdT Tb.qT Tb.tabQ Tb.qCellF
    Tb.offQ Tb.pinQ Tb.χK Tb.ιq Tb.hι x₀ (loopAverage_gauge F Pp gg C₀ hL₀) finite (fun _ _ _ _ => rfl) hAbs hAbs hBlk
    C.cupW C.cupW_unit C.hform C.εS C.hwS C.hdualF C.hbits S.hsupp S.hBflag S.hMo Tb.DtC Tb.DtT Tb.DtL (fun G eb hb a x =>
      QLabelData.toV _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Dt G eb hb a x)) h4C w hf
    hw htrans10 htrans4)⟩, ⟨rfl, HEq.rfl, HEq.rfl, fun _ => HEq.rfl⟩, fun _ => HEq.rfl,
    ⟨entriesInternalsQPhys T R F Pp gg PC O hO.gauge RQℓ hRQℓ RQℓ hRQℓ gR hgR hzero RdF RQ h_rq e C.Q C.crd C.spS S.Sq
    S.hcov S.hcovB S.hlive LB tagTr lineR Tb.codeLetter Tb.par Tb.Tab Tb.s Tb.nb Tb.hs Tb.hsdT Tb.qT Tb.tabQ Tb.qCellF
    Tb.offQ Tb.pinQ Tb.χK Tb.ιq Tb.hι x₀ (loopAverage_gauge F Pp gg C₀ hL₀) finite (fun _ _ _ _ => rfl) hAbs hAbs hBlk
    C.cupW C.cupW_unit C.hform C.εS C.hwS C.hdualF C.hbits S.hsupp S.hBflag S.hMo Tb.DtC Tb.DtT Tb.DtL (fun G eb hb a x =>
      QLabelData.toV _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Dt G eb hb a x)) h4C w hf
    hw htrans10 htrans4
      (fun _ _ _ _ _ => rfl) hcaps⟩⟩

end CutAssemblyQLive

end SymPlGH.Paper.Section17
