module

public import SymPlGH.Paper.Section17EntriesQPhase
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Paper.Section17SlotFormQPrograms

/-!
# Lemma 17.27 for Clifford summands: the face entries of the physical record tables

The data of the proof of Lemma 17.27 for Clifford summands (`EntriesInternalsQ`) for the face entries of type Q of
the physical record tables (`physFaceEntriesQ`), when the data of the closed last test at every face label are those of
its local matrices (`hDt`): the slots are the strands of the slot tables, the bits those of the data of the face label;
the coordinates of type Q embed into the coordinates of the fibre (`qBitEmbK`); the closed diagram is the decorated
closed expression of all the groups with its label references, whose atoms carry at every outer face label the face
labels propagated along their references (`qPathAt`) and the local matrices there (`qRefMat`); the arrays, the bit
parts and the strand programs are read off the data of the face label (`label_mat_split`, `label_bt_phase`,
`labelProg_kern`); the program of the entries is the Q value of the template of the last test, the phase sum of its bit
data times the arc program on its instantiated codes (`entriesInternalsQPhys`).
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

section CutAssemblyQParts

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
  {Dp : ℕ} (C : CodeFibre (Pp.gauge gg).fibre Dp) (O : CodeOps F) (hO : OpsLiteral C O)
  (RQℓ : ∀ x : Fin (physTables T R).letters, Mat F.dim (.letter (someL (physLetterT T R) x))
    (.tensor codeLetter (.letter (someL (physLetterT T R) x))))
  (hRQℓ : ∀ x, RReal (F := F) (RQℓ x))
  (RGℓ : ∀ x : Fin (physTables T R).letters, Mat F.dim (.letter (someL (physLetterT T R) x))
    (.tensor codeLetter (.letter (someL (physLetterT T R) x))))
  (hRGℓ : ∀ x, RReal (F := F) (RGℓ x))
  (gR : ∀ c : Fin (physTables T R).signature.coupons, RoleParity (physRoleOf T R c) →
    Mat F.dim (ofList (someL (physLetterT T R)) ((physTables T R).signature.input c))
      (ofList (someL (physLetterT T R)) ((physTables T R).signature.output c)))
  (hgR : ∀ c h, RReal (F := F) (gR c h))
  (hzero : ∀ X Y : Word (PLetter Lf.period), RReal (F := F) (0 : Mat F.dim X Y))
  {D : ℕ} [NeZero D] (rdF : ∀ x : Fin (physTables T R).letters, Fin D → ∀ b c : J₀,
    Matrix ((Pp.gauge gg).fibre.Idx (.letter (someL (physLetterT T R) x)) b c)
      ((Pp.gauge gg).fibre.Idx (.letter (someL (physLetterT T R) x)) b c) ℂ)
  (rdℓ : ∀ x : Fin (physTables T R).letters, Mat F.dim (.letter (someL (physLetterT T R) x))
    (.tensor codeLetter (.letter (someL (physLetterT T R) x))))
  (hrdℓ : ∀ x, RReal (F := F) (rdℓ x)) (e : Fin D ≃ Fin Dp)

set_option hygiene false in
local notation "PΦ" => (PlainPalette.fibre (Pp.gauge gg))

set_option hygiene false in
local notation "PL" => (someL (physLetterT T R))

set_option hygiene false in
local notation "PRo" => (physRoles T R)

set_option hygiene false in
local notation "PKG" =>
  (physKindG T R F (PlainPalette.fibre (Pp.gauge gg)) C O RQℓ hRQℓ RGℓ hRGℓ gR hgR hzero rdℓ hrdℓ hO)

set_option hygiene false in
local notation "PGr" G => (compiledGroupsOf Lf.toPeriodicLift.period_pos (physRoles T R).words physCollect (physCode G))

set_option hygiene false in
local notation "PEx" G => (compiledExprOf (physRoles T R) Lf.toPeriodicLift.period_pos physCollect (physCode G))

variable {live : ∀ x, Fin (pdim PΦ PL x) → Prop} [∀ x, DecidablePred (live x)]
  {Cq : QCoordsK (liveCoords (fullCoords PΦ PL) live)} {Gq : Type} [_root_.Group Gq] [DecidableEq Gq] {k : ℕ}
  (Q : QTuplesF Cq Gq k (sOf PRo)) {sd : ℕ} [NeZero sd] (crd : Gq × Fin k ↪ Fin sd)
  {dQ : Fin (physTables T R).letters → ℕ} (spS : ∀ x, Fin (dQ x) ≃ Fin (sd ^ sOf PRo x) × Fin (Cq.μx x))
  (Sq : ∀ (G : NonemptyConnectedPublicGraphInput) (t : Fin (tagCount (PEx G)) → Fin D),
    QSplitK (liveCoords (fullCoords PΦ PL) live) (liveFam (fullCoords PΦ PL) live
      (physKFam T R F Pp gg C O hO RQℓ hRQℓ RGℓ hRGℓ gR hgR hzero rdℓ hrdℓ e G t)) Cq)
  (hcov : ∀ G t a (b c : J₀) τ j i, (Sq G t).M₀ a b c τ j i ∈ R.L.complexEmbedding.range)
  (hcovB : ∀ G t a (b c : J₀) τ j i, (Sq G t).Bt a b c τ j i ∈ R.L.complexEmbedding.range)
  (hlive : ∀ (G : NonemptyConnectedPublicGraphInput) (t : Fin (tagCount (PEx G)) → Fin D) a (b c : J₀) j i,
    (¬ AllLive (fullCoords PΦ PL) live ((withReaders (physTables T R).signature).output a.1) j ∨
      ¬ AllLive (fullCoords PΦ PL) live ((withReaders (physTables T R).signature).input a.1) i) →
      physKFam T R F Pp gg C O hO RQℓ hRQℓ RGℓ hRGℓ gR hgR hzero rdℓ hrdℓ e G t a b c j i = 0)

set_option hygiene false in
local notation "PBf" G => (qBfQ (physRoles T R) R.L.complexEmbedding spS (Q.W₀ crd) (Sq G))

variable (LB : LetterBends PRo F (physLetterT T R))
  {Gl : Type} [CommGroup Gl] [DecidableEq Gl] (tagTr : Fin D → Gl) [MulAction Gl J₀]
  (lineR : LineLetter Lf.period → Equiv.Perm J₀)
  {mq Rq : ℕ} [NeZero Rq] (codeLetter : Fin mq → Fin 4 → Fin mq)
  {sdT : ℕ} [NeZero sdT] (par : Fin sdT → ZMod 2) (Tab : Fin mq → Matrix (Fin sdT) (Fin sdT) R.L.K)
  (s nb : Fin (physTables T R).letters → ℕ) (hs : ∀ x, 0 < s x)
  (hsdT : ∀ y, s ((PRo).letter (CompiledLetter.dualL y)) = s ((PRo).letter y))
  (qT : Bool × Fin ((withReaders (physTables T R).signature).coupons + (physTables T R).letters) →
    List (LocalEntry mq Rq × Bool))
  (tabQ : Program (Fin (Fintype.card J₀) × (Fin Rq × Fin ((withReaders (physTables T R).signature).coupons +
      (physTables T R).letters) × ConfigL D (1 + 2 * Lf.period)))
    (Fin mq × ZMod 2) (cellLAtBits Rq ((withReaders (physTables T R).signature).coupons + (physTables T R).letters) D
      (1 + 2 * Lf.period) (Fintype.card J₀))
    (prodBitEncoding (finBitEncoding mq) zBits))
  (qCellF : Bool → Fin ((withReaders (physTables T R).signature).coupons + (physTables T R).letters) → Config D → J₀ →
    LabVal D (1 + 2 * Lf.period) → LabVal D (1 + 2 * Lf.period) → QLocal)
  (offQ : Program ((Fin (Fintype.card J₀) × (List (Fin D) × List (Fin D))) ×
      QCode (withReaders (physTables T R).signature).coupons (physTables T R).letters
        (1 + 2 * Lf.period)) (List (Option (Fin 2)))
    (prodBitEncoding (prodBitEncoding (finBitEncoding (Fintype.card J₀)) (tuplesBits D))
      (qCodeEnc (withReaders (physTables T R).signature).coupons (physTables T R).letters
        (1 + 2 * Lf.period))) qOffBits)
  (pinQ : Program ((Fin (Fintype.card J₀) × (List (Fin D) × List (Fin D))) ×
      QCode (withReaders (physTables T R).signature).coupons (physTables T R).letters
        (1 + 2 * Lf.period)) (Option (Fin 2))
    (prodBitEncoding (prodBitEncoding (finBitEncoding (Fintype.card J₀)) (tuplesBits D))
      (qCodeEnc (withReaders (physTables T R).signature).coupons (physTables T R).letters
        (1 + 2 * Lf.period))) (optionBitEncoding (finBitEncoding 2)))
  (χK : Bool → Fin ((withReaders (physTables T R).signature).coupons + (physTables T R).letters) → List (ZMod 2))
  (ιq : R.L.K) (hι : ιq ^ 2 = -1)

variable (x₀ : J₀) (hL : LoopAverage C x₀)
    (finite : ∀ X Y : Word (PLetter Lf.period),
      (projectiveRay ℂ '' Set.range (F.read' : Diagram F.Gen X Y → _)).Finite)
    -- the readers and their absorption, and the laws of the grade controlled projectors at the collected blocks
    (hcomp : ∀ (x : Fin (physTables T R).letters) (v : Fin D) (b c : J₀),
      codeCompOf C ⟨rdℓ x, (hrdℓ x).mem⟩ b c (e v) = rdF x v b c)
    (hAbs : ∀ (x : Fin (physTables T R).letters) (v : Fin D) (b c : J₀), IsSortT PRo x →
      codeCompOf C ⟨RQℓ x, (hRQℓ x).mem⟩ b c (e v) * rdF x v b c = rdF x v b c ∧
        rdF x v b c * codeCompOf C ⟨RQℓ x, (hRQℓ x).mem⟩ b c (e v) = rdF x v b c)
    (hAbsG : ∀ (x : Fin (physTables T R).letters) (v : Fin D) (b c : J₀), IsSortT PRo x →
      codeCompOf C ⟨RGℓ x, (hRGℓ x).mem⟩ b c (e v) * rdF x v b c = rdF x v b c ∧
        rdF x v b c * codeCompOf C ⟨RGℓ x, (hRGℓ x).mem⟩ b c (e v) = rdF x v b c)
    (hBlk : ∀ bw : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀,
      PhysLegLaw T R F O RGℓ gR ((PRo).coupon (.block bw)) 0 ((PRo).words bw).length)
    -- the signed pure cups, the partners of the coordinates on the dual letters and the bits of the tuples
    (cupW : ∀ x : CompiledLetter Lf.period, Fin (pdim PΦ PL ((PRo).letter x)) → (R.L.toMatrixValuePresentation D).K)
    (hcupW : ∀ x t, R.σ (cupW x t) * (show R.L.K from cupW x t) = 1)
    (hform : PureCupFormLW PRo PΦ (physLetterT T R) LB (P := R.L.toMatrixValuePresentation D) R.L.complexEmbedding
      (sOf PRo) (sOf_dualL PRo) (qCrd crd) Q.frames (Q.tupWQ PRo crd cupW))
    (εS : ∀ y (_ _ : J₀), Fin (sd ^ sOf PRo y) → Fin 2)
    (hwS : ∀ x (l m : J₀) (d : Fin (dQ ((PRo).letter (CompiledLetter.dualL x)))) (e' : Fin (dQ ((PRo).letter x))),
      grSuppOn (qCrd crd) (sOf PRo) Q.SpF ((PRo).letter x) m l (qBitEmbK Q.hμ spS _ e') →
      (spS _ d).1 = relPartner PRo (sOf_dualL PRo) crd x (spS _ e').1 ∧ (spS _ d).2.val = (spS _ e').2.val →
      Q.tupWQ PRo crd cupW x l m (padWordEmb (qBitEmbK Q.hμ spS) _ (d, e', ())) =
        if εS ((PRo).letter x) m l (spS _ e').1 = 1 ∧ (spS _ e').2.val = 1 then -1 else 1)
    (hdualF : ∀ (x : CompiledLetter Lf.period) (t : Fin (pdim PΦ PL ((PRo).letter x))),
      ∃ t' : Fin (pdim PΦ PL ((PRo).letter (CompiledLetter.dualL x))),
        coordLabels PΦ PL _ t' = ((coordLabels PΦ PL _ t).2, (coordLabels PΦ PL _ t).1) ∧
          Q.grF _ t' = (Q.grF _ t)⁻¹ ∧ Q.tupF _ t' = Q.tupF _ t ∘ cupRevIdx PRo (sOf PRo) (sOf_dualL PRo) x)
    (hbits : ∀ x t, ∃ (ιm : Fin (sOf PRo x) → Fin k) (b : Fin (Cq.μx x)),
      Q.tupF x t = fun j => finProdFinEquiv (ιm j, qBit (Q.hμ x) b))
    -- the blocks of type Q: support on the fibre law, reading the tags through their references
    (hsupp : ∀ G t a p q, q 0 = p 0 → q (Fin.last _) = p (Fin.last _) →
      fibreLawP lineR (tagSteps tagTr) PRo (physRoleOf T R) (List.ofFn t, List.ofFn t) a p ≠ some q →
        (PBf G) t a p q = 0)
    (hBflag : ∀ G t k (r r' : TagRefs),
      refConfig (List.ofFn t, List.ofFn t) r = refConfig (List.ofFn t, List.ofFn t) r' →
        (PBf G) t (k, r) = (PBf G) t (k, r'))
    (hMo : ∀ G (z z' : Fin (tagCount (PEx G)) → Fin D)
      (a : RefAtomL (withReaders (physTables T R).signature) (1 + 2 * Lf.period)),
      (∀ p ∈ refPos a, (List.ofFn z).getD p 0 = (List.ofFn z').getD p 0) →
        padBlk (qBitEmbK Q.hμ spS) ((PBf G) z) (forgetL a) =
          padBlk (qBitEmbK Q.hμ spS) ((PBf G) z') (forgetL a))
    -- the label data of the printed templates at every exterior label
    (DtC : ∀ G, ∀ j (g : Group Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)), (PGr G)[j]? = some g →
      ∀ (l r : List (CompiledLetter Lf.period))
      (eb : Expr (physTables T R).signature ([CompiledLetter.even].map (PRo).letter)
        ((l ++ g.role.input ++ r).map (PRo).letter)),
      buildLayers PRo [.even] (((PGr G).take j).flatMap (Group.layers (PRo).words)) =
        some ⟨l ++ g.role.input ++ r, eb⟩ →
      l.length = g.posOf → ∀ a b : Fin (tagCount (PEx G)) → Fin D,
      keyOf (groupKeyPos PRo (stdConfig (PRo).words) g (prefixStateL PRo (stdConfig (PRo).words) (PGr G) j)) a =
        keyOf (groupKeyPos PRo (stdConfig (PRo).words) g (prefixStateL PRo (stdConfig (PRo).words) (PGr G) j)) b →
      ∀ x : J₀, QLabelDataV nb codeLetter R.L par Tab tabQ s (fun o => qAtomQC qT (id o)) id
        (qTabQ (tagSteps tagTr) (codeTrOf lineR) qCellF x (List.ofFn a, List.ofFn b))
        (qOffAt offQ (Fintype.equivFin J₀ x) (List.ofFn a, List.ofFn b))
        (qPinAt pinQ (Fintype.equivFin J₀ x) (List.ofFn a, List.ofFn b))
        (fun o => χK o.1 o.2.1) ιq
        (Fintype.equivFin J₀ x) (List.ofFn a, List.ofFn b)
        (qCmpExpr PRo ((qLegXs (l ++ g.role.input ++ r)
            (prefixStateL PRo (stdConfig (PRo).words) (PGr G) j).2.2.1).take g.posOf)
          (((qLegXs (l ++ g.role.input ++ r)
            (prefixStateL PRo (stdConfig (PRo).words) (PGr G) j).2.2.1).drop g.posOf).take g.role.input.length)
          ((l ++ g.role.input ++ r).drop (g.posOf + g.role.input.length))
          (castP rfl (congrArg (List.map (PRo).letter) (qLegXs_split (l ++ g.role.input ++ r) _ _ _))
            (decorateL (compiledRefsL PRo (stdConfig (PRo).words) (PGr G))
              (compiledReaderRefsL PRo (stdConfig (PRo).words) (PGr G)) (prefixExpr PRo eb) 0 0)))
        (qMatU PRo (physRoleOf T R) tagTr lineR (PBf G) (hsupp G) R.σ
          (qRelCupS PRo (sOf_dualL PRo) Cq.μx spS crd (K := R.L.K) εS) a b x))
    (DtT : ∀ G, ∀ j (w : List (CompiledLetter Lf.period))
      (eb : Expr (physTables T R).signature ([CompiledLetter.even].map (PRo).letter) (w.map (PRo).letter)),
      buildLayers PRo [.even] (((PGr G).take (j + 1)).flatMap (Group.layers (PRo).words)) = some ⟨w, eb⟩ →
      ∀ (a : Fin (tagCount (PEx G)) → Fin D) (x : J₀), QLabelDataV nb codeLetter R.L par Tab tabQ s
        (fun c => qAtomQC qT (qTestOc c)) qTestOc
        (qTabQ (tagSteps tagTr) (codeTrOf lineR) qCellF x (List.ofFn a, List.ofFn a))
        (qOffAt offQ (Fintype.equivFin J₀ x) (List.ofFn a, List.ofFn a))
        (qPinAt pinQ (Fintype.equivFin J₀ x) (List.ofFn a, List.ofFn a))
        (fun o => χK o.1 o.2.1) ιq
        (Fintype.equivFin J₀ x) (List.ofFn a, List.ofFn a)
        (.comp (PExpr.embedR (decorateL (compiledRefsL PRo (stdConfig (PRo).words) (PGr G))
          (compiledReaderRefsL PRo (stdConfig (PRo).words) (PGr G)) (prefixExpr PRo eb) 0 0))
          (PExpr.reflectR (decorateL (compiledRefsL PRo (stdConfig (PRo).words) (PGr G))
            (compiledReaderRefsL PRo (stdConfig (PRo).words) (PGr G)) (prefixExpr PRo eb) 0 0)))
        (matR dQ R.σ (qRefMat PRo (physRoleOf T R) tagTr lineR (List.ofFn a, List.ofFn a)
          ((PBf G) a) (hsupp G a) x)))
    (DtL : ∀ G, ∀ (eb : Expr (physTables T R).signature ([CompiledLetter.even].map (PRo).letter)
        (([] : List (CompiledLetter Lf.period)).map (PRo).letter)),
      buildLayers PRo [.even] ((PGr G).flatMap (Group.layers (PRo).words)) = some ⟨[], eb⟩ →
      ∀ (a b : Fin (tagCount (PEx G)) → Fin D) (x : J₀), QLabelDataV nb codeLetter R.L par Tab tabQ s
        (fun c => qAtomQC qT (qCopyOc c)) qCopyOc
        (qTabQ (tagSteps tagTr) (codeTrOf lineR) qCellF x (List.ofFn a, List.ofFn b))
        (qOffAt offQ (Fintype.equivFin J₀ x) (List.ofFn a, List.ofFn b))
        (qPinAt pinQ (Fintype.equivFin J₀ x) (List.ofFn a, List.ofFn b))
        (fun o => χK o.1 o.2.1) ιq
        (Fintype.equivFin J₀ x) (List.ofFn a, List.ofFn b)
        (.comp (PExpr.embedR (PExpr.copyAt true (decorateL (compiledRefsL PRo (stdConfig (PRo).words) (PGr G))
          (compiledReaderRefsL PRo (stdConfig (PRo).words) (PGr G)) (prefixExpr PRo eb) 0 0)))
          (PExpr.reflectR (PExpr.copyAt false (decorateL (compiledRefsL PRo (stdConfig (PRo).words) (PGr G))
            (compiledReaderRefsL PRo (stdConfig (PRo).words) (PGr G)) (prefixExpr PRo eb) 0 0))))
        (matR dQ R.σ (fun c : Bool × RefAtomL (withReaders (physTables T R).signature) (1 + 2 * Lf.period) =>
          cond c.1 (qRefMat PRo (physRoleOf T R) tagTr lineR (List.ofFn b, List.ofFn b) ((PBf G) b) (hsupp G b) x c.2)
            (qRefMat PRo (physRoleOf T R) tagTr lineR (List.ofFn a, List.ofFn a) ((PBf G) a) (hsupp G a) x c.2))))
    (DtTL : ∀ G, ∀ (eb : Expr (physTables T R).signature ([CompiledLetter.even].map (PRo).letter)
        (([] : List (CompiledLetter Lf.period)).map (PRo).letter)),
      buildLayers PRo [.even] ((PGr G).flatMap (Group.layers (PRo).words)) = some ⟨[], eb⟩ →
      ∀ (a : Fin (tagCount (PEx G)) → Fin D) (x : J₀), QLabelDataV nb codeLetter R.L par Tab tabQ s
        (fun c => qAtomQC qT ((false, qLiftAtom c) : QCode _ (physTables T R).letters _))
        (fun c => (false, qLiftAtom c))
        (qTabQ (tagSteps tagTr) (codeTrOf lineR) qCellF x (List.ofFn a, List.ofFn a))
        (qOffAt offQ (Fintype.equivFin J₀ x) (List.ofFn a, List.ofFn a))
        (qPinAt pinQ (Fintype.equivFin J₀ x) (List.ofFn a, List.ofFn a))
        (fun o => χK o.1 o.2.1) ιq
        (Fintype.equivFin J₀ x) (List.ofFn a, List.ofFn a)
        (decorateL (compiledRefsL PRo (stdConfig (PRo).words) (PGr G))
          (compiledReaderRefsL PRo (stdConfig (PRo).words) (PGr G)) (prefixExpr PRo eb) 0 0)
        (qRefMat PRo (physRoleOf T R) tagTr lineR (List.ofFn a, List.ofFn a) ((PBf G) a) (hsupp G a) x))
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
          (rootScale J₀ PRo)) (recTag PΦ (physLetterT T R) rdF) E ℓ () ()) t = c →
      tupleTagged E (fun ℓ => taggedValue (fun _ => D) (pdim PΦ PL) (vecMat w) (vecTag w) E ℓ () ()) t = c)
    (htrans4 : ∀ (E : Expr (physTables T R).signature [] []) (c₁ c₂ : ℂ), IsAlgebraic ℚ c₁ → IsAlgebraic ℚ c₂ →
      c₁ * Expr.value (pdim PΦ PL)
        (recMat PΦ (physLetterT T R)
          (couponGen (physLetterT T R) (fun c => RoleParity (physRoleOf T R c)) gR fun c h => (hgR c h).mem)
          (rootScale J₀ PRo)) E () () = c₂ →
      c₁ * Expr.value (pdim PΦ PL) (vecMat w) E () () = c₂)


set_option hygiene false in
local notation "PFE" => (physFaceEntriesQ T R F Pp gg C O hO RQℓ hRQℓ RGℓ hRGℓ gR hgR hzero rdF rdℓ hrdℓ e Q crd spS
  Sq hcov hcovB hlive LB tagTr lineR codeLetter par Tab s nb hs hsdT qT tabQ qCellF offQ pinQ χK ιq hι x₀ hL finite
  hcomp hAbs hAbsG hBlk cupW hcupW hform εS hwS hdualF hbits hsupp hBflag hMo DtC DtT DtL DtTL h4C w hf hw htrans10
  htrans4)

set_option hygiene false in
local notation "EB" G:max => (Classical.choose (buildLayers_of_run PRo [.even] [] _ (physGroups_fit T R G)))

set_option hygiene false in
local notation "HB" G:max => (Classical.choose_spec (buildLayers_of_run PRo [.even] [] _ (physGroups_fit T R G)))

set_option hygiene false in
local notation "LEx" G:max => (decorateL (compiledRefsL PRo (stdConfig (PRo).words) (PGr G))
  (compiledReaderRefsL PRo (stdConfig (PRo).words) (PGr G)) (prefixExpr PRo (EB G)) 0 0)

set_option hygiene false in
local notation "DT" G:max z:max b:max => (DtTL G (EB G) (HB G) z b).data

set_option hygiene false in
local notation "TMP" G:max => (qTemplateOf nb s (fun c => qAtomQC qT ((false, qLiftAtom c) :
  QCode _ (physTables T R).letters _)) (fun c => (false, qLiftAtom (nL := (physTables T R).letters) c)) (LEx G))

set_option hygiene false in
local notation "BITS" G:max z:max b:max => ((qBitQOf tagTr lineR (Fintype.equivFin J₀) qCellF offQ pinQ χK ιq).run
  ((Fintype.equivFin J₀ b, (List.ofFn z, List.ofFn z)), (TMP G).2))

include hs in
/-- **The program of the face labels at a face label** is the phase sum of the bit data of the template of the last
test times the arc program on its instantiated codes. -/
theorem physQ_face_run (G : NonemptyConnectedPublicGraphInput) (z : Fin (tagCount (PEx G)) → Fin D) (b : J₀) :
    (physQFaceProgram (D := D) T R tagTr lineR codeLetter par Tab s nb qT tabQ qCellF offQ pinQ χK ιq).run
        ((G, List.ofFn z), Fintype.equivFin J₀ b) =
      (BITS G z b).1 * (strandValueProgram R.L par Tab).run ((TMP G).1.map (qInstantiateL codeLetter
        (tabOfProgramAt tabQ (Fintype.equivFin J₀ b)) (List.ofFn z, List.ofFn z) (BITS G z b).2)) := by
  have hv := physQFaceProgram_run_qValueL (D := D) T R tagTr lineR codeLetter par Tab s nb qT tabQ qCellF offQ pinQ χK
    ιq G z b
  have hp := qLastTestProgram_run PRo Lf.toPeriodicLift.period_pos physRoleCode physCollect physCode
    (publicGroupsProgram mapContourProgram (physCharge Lf hdiag scale frt hr₀ hrh₀ hW₀) (fintypeBits _)
      Lf.toPeriodicLift.period_pos physRoleCode) (physGroups_run T R) s nb qT G
  have ht := hp.trans (qTestLast_eq PRo s nb hs qT (PGr G) (EB G) (HB G))
  rw [hv, ht, qValueL]

attribute [local irreducible] SymPlGH.Evaluation.Ordinary.TypedRecord.tagCount
  SymPlGH.Evaluation.Ordinary.TypedRecord.compiledExprOf

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
/-- **The program of the face entries at a face label** is the phase sum of the bit data of the template of the last
test times the value of the closed strand program of its instantiated codes. -/
theorem physQ_closed (G : NonemptyConnectedPublicGraphInput)
    (z : Fin (tagCount ((PFE).eval.expr G)) → Fin (PFE).eval.d) (b : (PFE).Λ) :
    (PFE).faceProgram.run ((G, List.ofFn z), (PFE).eJ b) =
      (BITS G z b).1 * Strand.value par (((((TMP G).1.map (qInstantiateL codeLetter
        (tabOfProgramAt tabQ (Fintype.equivFin J₀ b)) (List.ofFn z, List.ofFn z) (BITS G z b).2))).map
          MoveCode.decode).map fun μ => μ.1.toMove Tab) := by
  have he : tagCount ((PFE).eval.expr G) = tagCount (PEx G) := by
    dsimp only [physFaceEntriesQ, TypedRecordPartsQ.evaluation]
    rfl
  kernel_exact (physQ_face_run T R tagTr lineR codeLetter par Tab s nb hs qT tabQ qCellF offQ pinQ χK ιq G
    (fun i => z (Fin.cast he.symm i)) b).trans
    (congrArg (fun v => (BITS G (fun i => z (Fin.cast he.symm i)) b).1 * v)
      (label_strandValueProgram_template (DT G (fun i => z (Fin.cast he.symm i)) b)
        (BITS G (fun i => z (Fin.cast he.symm i)) b).2))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8192 in
include hlive hcov hcovB hs hsdT hι x₀ hL finite hcomp hAbs hAbsG hBlk cupW hcupW hform εS hwS hdualF hbits hsupp hBflag
  hMo DtC DtT DtL DtTL h4C w hf hw htrans10 htrans4 in
/-- **The data of Lemma 17.27 for the face entries of type Q of the physical record tables**, when the data of
the closed last test at every face label are those of its local matrices (`hDt`) and the kinds of the entries of
every kind have their caps first (`hcaps`). -/
def entriesInternalsQPhys
    (hDt : ∀ G eb hb (z : Fin (tagCount (PEx G)) → Fin D) (x : J₀), (DtTL G eb hb z x).mat' =
      qRefMat PRo (physRoleOf T R) tagTr lineR (List.ofFn z, List.ofFn z) ((PBf G) z) (hsupp G z) x)
    (hcaps : ∀ o, SymPlGH.Paper.Section17Slots.KindsCapsFirst (fun tb : LocalEntry mq Rq × Bool => tb.1.1.1) (qT o)) :
    EntriesInternalsQ PFE where
  sd := sdT
  par := par
  mT := mq
  tab := Tab
  ι := ιq
  hι := hι
  s := s
  dQ := dQ
  nb := nb
  μ G z b := (DT G z b).μ
  bx G z b := (DT G z b).bx
  sp G z b := (DT G z b).sp
  emb := qBitEmbK Q.hμ spS
  emb_inj := qBitEmbK_injective Q.hμ spS Q.pos
  LA := RefAtomL (withReaders (physTables T R).signature) (1 + 2 * Lf.period)
  forget := forgetL
  lexpr G := LEx G
  pathIn G z (b : J₀) c := qPathAt tagTr lineR (List.ofFn z, List.ofFn z) b c
  law G z c p :=
    (fibreLawP lineR (tagSteps tagTr) PRo (physRoleOf T R) (List.ofFn z, List.ofFn z) (forgetL c) (p : Path J₀ _) :
      Option (Path J₀ _))
  loc G z (b : J₀) := qRefMat PRo (physRoleOf T R) tagTr lineR (List.ofFn z, List.ofFn z) ((PBf G) z) (hsupp G z) b
  face_loc G z b := congrArg R.L.complexEmbedding
    (lvalB_lastTest_value PRo (physRoleOf T R) (physRoles_roleOf_coupon T R) tagTr lineR (qBitEmbK Q.hμ spS)
      (qBitEmbK_injective Q.hμ spS Q.pos) (PBf G) (hsupp G) (PGr G) (EB G) (HB G) z b)
  loc_blk G z b c p' h :=
    (padBlk_frame_map (qBitEmbK Q.hμ spS) (qBitEmbK_injective Q.hμ spS Q.pos) (PBf G)
      R.L.complexEmbedding z (forgetL c) _ p').trans
      (congrArg (fun M => wordFrame (embFrame (K := ℂ) (Λ := J₀) (qBitEmbK Q.hμ spS))
          ((withReaders (physTables T R).signature).output c.1) p' * M.map R.L.complexEmbedding)
        (qRefMat_of_law PRo (physRoleOf T R) tagTr lineR (PBf G) (hsupp G) z b c p' h).symm)
  loc_none G z b c h := qRefMat_of_law_none PRo (physRoleOf T R) tagTr lineR (PBf G) (hsupp G) z b c h
  M₀ G z b c := labelM0 (DT G z b) c
  Bt G z b c := labelBt (DT G z b) c
  loc_split G z b c h := (congrFun (hDt G (EB G) (HB G) z b) c).symm.trans (label_mat_split (DT G z b) c h)
  Bt_phase G z b c h o i := label_bt_phase (DT G z b) hι c h o i
  prog G z b c k := labelProg (L := R.L) (sd := sdT) (Tab := Tab) (codeLetter := codeLetter) (tabP := tabQ)
    (j := Fintype.equivFin J₀ b) (z := (List.ofFn z, List.ofFn z))
    (atomQ := fun c => qAtomQC qT ((false, qLiftAtom c) : QCode _ (physTables T R).letters _)) c k
  prog_kern G z b c h k y w' := labelProg_kern (DT G z b) c h k y w'
  prog_tab G z b c _ k := labelProg_tab c k
  progBound := Finset.univ.sup fun o => (qT o).length
  prog_length G z b c _ k := (labelProg_length c k).trans_le (by
    simpa only [qAtomQC, List.length_map] using
      Finset.le_sup (f := fun o => (qT o).length) (Finset.mem_univ (false, (qLiftAtom c).1)))
  prog_range G z b c h k := labelProg_range (DT G z b) c h k
  prog_width G z b c h k := labelProg_width (DT G z b) c h k
  prog_homog G z b c h k := labelProg_homog (DT G z b) c h k
  prog_caps G z b c _ k := labelProg_capsFirst c k (kindsCapsFirst_qAtomQC qT _ (hcaps _))
  slotBound := Finset.univ.sup fun k : Fin (withReaders (physTables T R).signature).coupons =>
    strandLen s ((withReaders (physTables T R).signature).input k) +
      strandLen s ((withReaders (physTables T R).signature).output k)
  slots_le c :=
    have h := Finset.le_sup (f := fun k : Fin (withReaders (physTables T R).signature).coupons =>
      strandLen s ((withReaders (physTables T R).signature).input k) +
        strandLen s ((withReaders (physTables T R).signature).output k)) (Finset.mem_univ (forgetL c).1)
    ⟨le_trans (Nat.le_add_right _ _) h, le_trans (Nat.le_add_left _ _) h⟩
  phase G z b := (BITS G z b).1
  phase_sum G z b := by
    have hbit := qBitQOf_run tagTr lineR (Fintype.equivFin J₀) qCellF offQ pinQ χK ιq (Fintype.equivFin J₀ b)
      (List.ofFn z, List.ofFn z) (TMP G).2
    rw [(Fintype.equivFin J₀).symm_apply_apply b] at hbit
    have h := (congrArg (fun v => IsQPhaseSum ιq (Prod.fst v)) hbit).mpr (label_phase_sum (DT G z b) hι _ _)
    exact h.map R.L.complexEmbedding
  codes G z b := (TMP G).1.map (qInstantiateL codeLetter (tabOfProgramAt tabQ (Fintype.equivFin J₀ b))
    (List.ofFn z, List.ofFn z) (BITS G z b).2)
  closed G z b := physQ_closed T R F Pp gg C O hO RQℓ hRQℓ RGℓ hRGℓ gR hgR hzero rdF rdℓ hrdℓ e Q crd spS
      Sq hcov hcovB hlive LB tagTr lineR codeLetter par Tab s nb hs hsdT qT tabQ qCellF offQ pinQ χK ιq hι x₀ hL finite
      hcomp hAbs hAbsG hBlk cupW hcupW hform εS hwS hdualF hbits hsupp hBflag hMo DtC DtT DtL DtTL h4C w hf hw htrans10
      htrans4 G z b
  closed_range G z b := (label_closed_valid (DT G z b) (BITS G z b).2).1
  closed_width G z b := (label_closed_valid (DT G z b) (BITS G z b).2).2.1
  closed_homog G z b := (label_closed_valid (DT G z b) (BITS G z b).2).2.2

end CutAssemblyQParts

end SymPlGH.Paper.Section17
