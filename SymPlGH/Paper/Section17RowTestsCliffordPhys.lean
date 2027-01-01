module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutAssemblyQParts
public import SymPlGH.Paper.Section17RowTests
public import SymPlGH.Paper.Section17RowTestsCliffordQTW
public import SymPlGH.Util.KernelRefl

/-!
# The row tests of the face entries of type Q of the physical record tables (Lemma 17.24)

The face entries of type Q of the physical record tables (`physFaceEntriesQ`) have row tests on Clifford summands
(`cliffordRowTests_physFaceEntriesQ`): their witness is the cap rule of the printed steps, with the links of the prefix
witness at every input.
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
open Matrix
open scoped Matrix Kronecker BigOperators

namespace Ribbon

section Letters

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0}
  (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

end Letters

section EntryV

variable {Gt : Type} [CommGroup Gt] [DecidableEq Gt] {N : ℕ} {W : Type}
  {L : PlanarCounting.Statement.ExactFieldPresentation}
  {Tb : TypedRecordTables L} (ρ : CompiledRoles Tb N W) (roleOf : Fin Tb.signature.coupons → CompiledRole N W)
  (hinj : ∀ k, roleOf (ρ.coupon k) = k) [NeZero Tb.letters]
  {D : ℕ} [NeZero D] (tagTr : Fin D → Gt)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction Gt J₀] (lineR : LineLetter N → Equiv.Perm J₀)
  {nJ : ℕ} (eJ : J₀ ≃ Fin nJ)
  {dQ dB : Fin Tb.letters → ℕ} (emb : ∀ x, Fin (dQ x) → Fin (dB x)) (hemb : ∀ x, Function.Injective (emb x))
  {kt : ℕ}
  (Bf : (Fin kt → Fin D) → ∀ a : RefAtom (withReaders Tb.signature),
    Path J₀ ((withReaders Tb.signature).input a.1) → Path J₀ ((withReaders Tb.signature).output a.1) →
    Matrix (WordIdx dQ ((withReaders Tb.signature).output a.1)) (WordIdx dQ ((withReaders Tb.signature).input a.1)) L.K)
  (hsupp : ∀ t a p q, q 0 = p 0 → q (Fin.last _) = p (Fin.last _) →
    fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a p ≠ some q → Bf t a p q = 0)
  {m R : ℕ} [NeZero R] (codeLetter : Fin m → Fin 4 → Fin m)
  {sdT : ℕ} [NeZero sdT] (par : Fin sdT → ZMod 2) (Tab : Fin m → Matrix (Fin sdT) (Fin sdT) L.K)
  (s nb : Fin Tb.letters → ℕ) (hs : ∀ x, 0 < s x)
  (qT : Bool × Fin ((withReaders Tb.signature).coupons + Tb.letters) → List (LocalEntry m R × Bool))
  (tabQ : Program (Fin nJ × (Fin R × Fin ((withReaders Tb.signature).coupons + Tb.letters) × ConfigL D (1 + 2 * N)))
    (Fin m × ZMod 2) (cellLAtBits R ((withReaders Tb.signature).coupons + Tb.letters) D (1 + 2 * N) nJ)
    (prodBitEncoding (finBitEncoding m) zBits))
  (qCellF : Bool → Fin ((withReaders Tb.signature).coupons + Tb.letters) → Config D → J₀ →
    LabVal D (1 + 2 * N) → LabVal D (1 + 2 * N) → QLocal)
  (offQ : Program ((Fin nJ × (List (Fin D) × List (Fin D))) × QCode (withReaders Tb.signature).coupons Tb.letters
      (1 + 2 * N)) (List (Option (Fin 2)))
    (prodBitEncoding (prodBitEncoding (finBitEncoding nJ) (tuplesBits D))
      (qCodeEnc (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N))) qOffBits)
  (pinQ : Program ((Fin nJ × (List (Fin D) × List (Fin D))) × QCode (withReaders Tb.signature).coupons Tb.letters
      (1 + 2 * N)) (Option (Fin 2))
    (prodBitEncoding (prodBitEncoding (finBitEncoding nJ) (tuplesBits D))
      (qCodeEnc (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N))) (optionBitEncoding (finBitEncoding 2)))
  (χK : Bool → Fin ((withReaders Tb.signature).coupons + Tb.letters) → List (ZMod 2))
  (ιq : L.K) (hι : ιq ^ 2 = -1)

end EntryV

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

open scoped Notation.PΦ SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PL Notation.PRo Notation.PKG
  Notation.PGr Notation.PEx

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

set_option maxHeartbeats 930000 in
include hlive hcov hcovB hs hsdT hι x₀ hL finite hcomp hAbs hAbsG hBlk cupW hcupW hform εS hwS hdualF hbits hsupp hBflag
  hMo DtC DtT DtL DtTL h4C w hf hw htrans10 htrans4 in
/-- **The face entries of type Q of the physical record tables have row tests on Clifford summands.** -/
theorem cliffordRowTests_physFaceEntriesQ :
    CliffordRowTests (physFaceEntriesQ T R F Pp gg C O hO RQℓ hRQℓ RGℓ hRGℓ gR hgR hzero rdF rdℓ hrdℓ e Q crd spS
      Sq hcov hcovB hlive LB tagTr lineR codeLetter par Tab s nb hs hsdT qT tabQ qCellF offQ pinQ χK ιq hι x₀ hL finite
      hcomp hAbs hAbsG hBlk cupW hcupW hform εS hwS hdualF hbits hsupp hBflag hMo DtC DtT DtL DtTL h4C w hf hw htrans10
      htrans4) := by
  refine ⟨cliffordRowTestsAt_QTW (ρ := PRo) (roleOf := physRoleOf T R) (hinj := physRoles_roleOf_coupon T R) (Cf :=
          C)
          (κ := R.L.complexEmbedding) (e := e) (hsd := sOf_dualL PRo) (crd := crd) (hμ := Q.hμ) (spS := spS)
          (W₀ := Q.W₀ crd) (tagTr := tagTr) (lineR := lineR) (eJ := Fintype.equivFin J₀) (spQ := Q.SpF)
          (hspQ := Q.spF_bits hbits) (hN := Lf.toPeriodicLift.period_pos)
          (roleCode := physRoleCode) (collect := physCollect) (hcollect := physCollect_perm T R) (code := physCode)
          (hcode := recordTreeCode_correct mapContourProgram)
          (groupsP := publicGroupsProgram mapContourProgram (physCharge Lf hdiag scale frt hr₀ hrh₀ hW₀) (fintypeBits _)
            Lf.toPeriodicLift.period_pos physRoleCode) (hgroups := physGroups_run T R) (Sq := Sq)
          (codeLetter := codeLetter) (par := par) (Tab := Tab) (s := s) (nb := nb) (hs := hs)
          (hsdT := hsdT) (qT := qT) (tabQ := tabQ) (qCellF := qCellF) (offQ := offQ) (pinQ := pinQ) (χK := χK) (ιq := ιq)
          (hι := hι) hO x₀ hL (readingFamily_rays_finite hO finite (D * D)) R.σ
          (fun z => R.L.complexEmbedding.injective (by rw [R.hσ, R.hσ, star_star])) R.hσ (Q.tupWQ PRo crd cupW)
          (fun x l m y => tupW_unit PRo PΦ (physLetterT T R) (sOf PRo) (qCrd crd) Q.grQ Q.tupQ cupW R.σ hcupW x l m y) εS
          hwS Q.pos
          (Q.spF_dual PRo (sOf_dualL PRo) hdualF) (Q.letter_proj_f crd) (physGroups_fit T R)
          (fun G => qAtomFramesLive PRo C R.L.complexEmbedding e R.σ R.hσ Q crd spS (fun a => (PKG a).legs)
            (fun a => (PKG a).idx) (fun a => (PKG a).Ψ) (fun a => (PKG a).G) (fun a => (PKG a).G_real)
            (fun a => (PKG a).dec) (hlive G) (Sq G) (hcov G) (hcovB G) _
            (physKindG_idx_lt T R F Pp gg C O hO RQℓ hRQℓ RGℓ hRGℓ gR hgR hzero rdℓ hrdℓ G))
          (fun G => qBentFramesLive PRo C R.L.complexEmbedding e R.σ R.hσ Q crd spS (fun a => (PKG a).legs)
            (fun a => (PKG a).idx) (fun a => (PKG a).Ψ) (fun a => (PKG a).G) (fun a => (PKG a).G_real)
            (fun a => (PKG a).dec) (hlive G) (Sq G) (hcov G) (hcovB G) LB (sOf_dualL PRo) cupW hform _
            (physKindG_idx_lt T R F Pp gg C O hO RQℓ hRQℓ RGℓ hRGℓ gR hgR hzero rdℓ hrdℓ G))
          hsupp hBflag hMo
          (fun G => firstGuard_lt_of_run PRo _ (physGroups_fit T R G)
            (groupKind_compiledGroupsOf Lf.toPeriodicLift.period_pos (PRo).words physCollect (physCode G)))
          _ (physQ_record_avg T R F Pp gg C O hO RQℓ hRQℓ RGℓ hRGℓ gR hgR hzero rdF rdℓ hrdℓ e Q crd spS Sq hcov hcovB
            hlive
            hcomp hAbs hAbsG hBlk w hf hw htrans10) DtC DtT DtL DtTL ⟨x₀⟩, ?_, fun _ => ?_, fun _ => ?_⟩ <;> (apply heq_of_eq; kernel_refl)

end CutAssemblyQParts

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
