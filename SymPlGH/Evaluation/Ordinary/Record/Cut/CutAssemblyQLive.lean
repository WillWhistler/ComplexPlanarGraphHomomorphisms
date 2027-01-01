module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutAssemblyQParts
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutAssemblyM
public import SymPlGH.Evaluation.Ordinary.Record.Strands.PureCupFramesW
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The typed record evaluation of type Q at the cut on the live coordinates

The facts of type Q that the typed record evaluation of type Q at the cut reads, grouped by what they are about. On
the gauged fibre of a plain palette: the live coordinates, bit coordinates of type Q on them, grades and index tuples of
the matrix parts and of every coordinate of the fibre (`QTuplesF`), the pure cups in the form of the graded frames of
the whole fibre, partners of the coordinates on the dual letters and one bit on every strand of a tuple
(`CutQCoords`); the bit split of the restriction of the fibre family to the live coordinates at every tuple of tags,
the family vanishing off the tuples of live letters, with entries in the range of the embedding, its blocks supported
on the fibre law, reading the tags through the configuration of their references and depending on the tags at the
positions of the references only (`CutQSplit`); the tables of type Q and the label data of the printed templates at
every exterior label (`CutQTables`). With these and the facts of the fibre tables shared with type M, the physical
record tables have a typed record evaluation (`nonempty_faceEntries_cutQ`): in the gauge the support controls absorb
the readers (`conj_absorb`), and the loop average passes to the gauge (`loopAverage_gauge`).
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

open scoped Notation.PΦ Notation.PC SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PL_q Notation.PRo
  Notation.RdF_2

set_option hygiene false in
local notation "PKG" =>
  (physKindG T R F (PlainPalette.fibre (Pp.gauge gg)) (CodeFibre.gauge Pp gg C₀) O RQℓ hRQℓ RQℓ hRQℓ gR hgR hzero RQ
    h_rq hO.gauge)

open scoped Notation.PGr Notation.PEx

set_option hygiene false in
local notation "PFam" t =>
  (physKFam T R F Pp gg (CodeFibre.gauge Pp gg C₀) O hO.gauge RQℓ hRQℓ RQℓ hRQℓ gR hgR hzero RQ h_rq e _ t)

variable (LB : LetterBends PRo F (physLetterT T R))
  {Gl : Type} [CommGroup Gl] [DecidableEq Gl] (tagTr : Fin D → Gl) [MulAction Gl J₀]
  (lineR : LineLetter Lf.period → Equiv.Perm J₀)

/-- **The coordinates of type Q of the gauged fibre on its live coordinates** (Theorem 17.23, restriction to the read
projections; Lemma 17.27, Clifford summands): a set of live coordinates of every letter, bit coordinates of type Q
on the live
coordinates (`Cq`), grades and index tuples of their matrix parts and of every coordinate of the fibre (`Q`),
coordinates `crd` of the grades and indices and a split `spS` of the strand coordinates of the tables; the pure cups,
signed by the weights `cupW` of the coordinates of their letter legs (Theorem 17.23, the cup of `A` the coproduct of a
unit; Lemma 17.27), units for the involution (`cupW_unit`), have the form of the graded frames of the whole fibre
(`hform`), and on the coordinates paired by the relaxed cups their weight is the sign of the sector `εS` times the bit
(`hwS`); every coordinate has a partner on the dual letter with exchanged labels, the inverse grade and the reversed
tuple (`hdualF`), and every tuple of type Q carries one bit on all its strands (`hbits`). -/
structure CutQCoords : Type 1 where
  /-- The live coordinates of a letter. -/
  live : ∀ x, Fin (pdim PΦ PL x) → Prop
  [dec : ∀ x, DecidablePred (live x)]
  /-- The split of the live coordinates into matrix parts and bits. -/
  Cq : QCoordsK (liveCoords (fullCoords PΦ PL) live)
  /-- The group of grades of the matrix parts. -/
  Gq : Type
  [grp : _root_.Group Gq]
  [deq : DecidableEq Gq]
  /-- The number of indices of the tuples. -/
  k : ℕ
  /-- The grades and index tuples of the matrix parts and of the coordinates of the fibre. -/
  Q : QTuplesF Cq Gq k (sOf PRo)
  /-- The number of strand coordinates of a slot. -/
  sd : ℕ
  [nz : NeZero sd]
  /-- The strand coordinates of the grades and indices. -/
  crd : Gq × Fin k ↪ Fin sd
  /-- The number of table coordinates of a letter. -/
  dQ : Fin (physTables T R).letters → ℕ
  /-- The table coordinates of a letter as strand coordinates and bits. -/
  spS : ∀ x, Fin (dQ x) ≃ Fin (sd ^ sOf PRo x) × Fin (Cq.μx x)
  /-- The weights of the coordinates of the letter legs of the pure cups. -/
  cupW : ∀ x : CompiledLetter Lf.period, Fin (pdim PΦ PL ((PRo).letter x)) → (R.L.toMatrixValuePresentation D).K
  hform : PureCupFormLW PRo PΦ (physLetterT T R) LB (P := R.L.toMatrixValuePresentation D) R.L.complexEmbedding
    (sOf PRo) (sOf_dualL PRo) (qCrd crd) Q.frames (Q.tupWQ PRo crd cupW)
  /-- The weights of the pure cups are units for the involution: `σ(w) * w = 1`. -/
  cupW_unit : ∀ x t, R.σ (cupW x t) * (show R.L.K from cupW x t) = 1
  /-- The sector of a strand coordinate of the letter leg of a cup at its labels. -/
  εS : ∀ y (_ _ : J₀), Fin (sd ^ sOf PRo y) → Fin 2
  /-- On the supported coordinates paired by the relaxed cup, the weight of the cup is the sign of the sector times the
  bit. -/
  hwS : ∀ x (l m : J₀) (d : Fin (dQ ((PRo).letter (CompiledLetter.dualL x)))) (e' : Fin (dQ ((PRo).letter x))),
    grSuppOn (qCrd crd) (sOf PRo) Q.SpF ((PRo).letter x) m l (qBitEmbK Q.hμ spS _ e') →
    (spS _ d).1 = relPartner PRo (sOf_dualL PRo) crd x (spS _ e').1 ∧ (spS _ d).2.val = (spS _ e').2.val →
    Q.tupWQ PRo crd cupW x l m (padWordEmb (qBitEmbK Q.hμ spS) _ (d, e', ())) =
      if εS ((PRo).letter x) m l (spS _ e').1 = 1 ∧ (spS _ e').2.val = 1 then -1 else 1
  hdualF : ∀ (x : CompiledLetter Lf.period) (t : Fin (pdim PΦ PL ((PRo).letter x))),
    ∃ t' : Fin (pdim PΦ PL ((PRo).letter (CompiledLetter.dualL x))),
      coordLabels PΦ PL _ t' = ((coordLabels PΦ PL _ t).2, (coordLabels PΦ PL _ t).1) ∧
        Q.grF _ t' = (Q.grF _ t)⁻¹ ∧ Q.tupF _ t' = Q.tupF _ t ∘ cupRevIdx PRo (sOf PRo) (sOf_dualL PRo) x
  hbits : ∀ x t, ∃ (ιm : Fin (sOf PRo x) → Fin k) (b : Fin (Cq.μx x)),
    Q.tupF x t = fun j => finProdFinEquiv (ιm j, qBit (Q.hμ x) b)

attribute [local instance] CutQCoords.dec CutQCoords.grp CutQCoords.deq CutQCoords.nz

variable {LB} (C : CutQCoords T R F Pp gg LB (D := D))

set_option hygiene false in
local notation "QBs" G =>
  (qBfQ (physRoles T R) R.L.complexEmbedding C.spS (C.Q.W₀ C.crd) (Sq G))

set_option maxHeartbeats 710000 in
/-- **The bit split of type Q of the fibre family on the live coordinates** (Lemma 17.27): the
family of the configured data vanishes off the tuples of live letters at every tuple of tags (`hlive`); its
restriction to the live coordinates splits into matrix parts and bit parts over the coordinates of type Q (`Sq`), both
with entries in the range of the embedding (`hcov`, `hcovB`); the blocks of type Q vanish off the fibre law at common
end labels (`hsupp`), read the tags through the configuration of their references (`hBflag`) and depend only on the
tags at the positions of the references (`hMo`). -/
structure CutQSplit where
  hlive : ∀ (G : NonemptyConnectedPublicGraphInput) (t : Fin (tagCount (PEx G)) → Fin D) a (b c : J₀) j i,
    (¬ AllLive (fullCoords PΦ PL) C.live ((withReaders (physTables T R).signature).output a.1) j ∨
      ¬ AllLive (fullCoords PΦ PL) C.live ((withReaders (physTables T R).signature).input a.1) i) →
      (PFam t) a b c j i = 0
  /-- The bit split at every tuple of tags. -/
  Sq : ∀ (G : NonemptyConnectedPublicGraphInput) (t : Fin (tagCount (PEx G)) → Fin D),
    QSplitK (liveCoords (fullCoords PΦ PL) C.live) (liveFam (fullCoords PΦ PL) C.live (PFam t)) C.Cq
  hcov : ∀ G t a (b c : J₀) τ j i, (Sq G t).M₀ a b c τ j i ∈ R.L.complexEmbedding.range
  hcovB : ∀ G t a (b c : J₀) τ j i, (Sq G t).Bt a b c τ j i ∈ R.L.complexEmbedding.range
  hsupp : ∀ G t a p q, q 0 = p 0 → q (Fin.last _) = p (Fin.last _) →
    fibreLawP lineR (tagSteps tagTr) PRo (physRoleOf T R) (List.ofFn t, List.ofFn t) a p ≠ some q →
      (QBs G) t a p q = 0
  hBflag : ∀ G t k (r r' : TagRefs),
    refConfig (List.ofFn t, List.ofFn t) r = refConfig (List.ofFn t, List.ofFn t) r' →
      (QBs G) t (k, r) = (QBs G) t (k, r')
  hMo : ∀ G (z z' : Fin (tagCount (PEx G)) → Fin D)
    (a : RefAtomL (withReaders (physTables T R).signature) (1 + 2 * Lf.period)),
    (∀ p ∈ refPos a, (List.ofFn z).getD p 0 = (List.ofFn z').getD p 0) →
      padBlk (qBitEmbK C.Q.hμ C.spS) ((QBs G) z) (forgetL a) =
        padBlk (qBitEmbK C.Q.hμ C.spS) ((QBs G) z') (forgetL a)

variable {C} (S : CutQSplit T R F Pp gg C₀ O hO RQℓ hRQℓ RQ h_rq gR hgR hzero e tagTr lineR C)

set_option hygiene false in
local notation "QBf" G =>
  (qBfQ (physRoles T R) R.L.complexEmbedding C.spS (C.Q.W₀ C.crd) (S.Sq G))

set_option hygiene false in
local notation "QCup" =>
  (qRelCupS (physRoles T R) (sOf_dualL (physRoles T R)) C.Cq.μx C.spS C.crd (K := R.L.K) C.εS)

set_option maxHeartbeats 460000 in
/-- **The tables of type Q and the label data of the printed templates** (Lemma 17.27, Clifford
summands; Lemma 17.26): the code letters, the
slot tables `Tab` with their parities, the numbers of slots `s` (equal at dual letters) and of bits `nb`, the local
entries `qT`, the cell program `tabQ`, the cells `qCellF`, the offset program `offQ`, the pin program `pinQ`, the
exponent cells `χK` of the codes and a square root `ιq` of `-1`; with them the printed templates of every exterior
label
carry their label data: at the comparison of every group (`DtC`), at the test of every prefix (`DtT`), at the
copied and
at the closed last layer (`DtL`, `DtTL`). -/
structure CutQTables where
  /-- The number of code letters. -/
  mq : ℕ
  /-- The number of rows of the local entries. -/
  Rq : ℕ
  [nzR : NeZero Rq]
  /-- The code letters. -/
  codeLetter : Fin mq → Fin 4 → Fin mq
  /-- The size of the slot tables. -/
  sdT : ℕ
  [nzT : NeZero sdT]
  /-- The parities of the slot coordinates. -/
  par : Fin sdT → ZMod 2
  /-- The slot tables of the code letters. -/
  Tab : Fin mq → Matrix (Fin sdT) (Fin sdT) R.L.K
  /-- The numbers of slots of the letters. -/
  s : Fin (physTables T R).letters → ℕ
  /-- The numbers of bits of the letters. -/
  nb : Fin (physTables T R).letters → ℕ
  hs : ∀ x, 0 < s x
  hsdT : ∀ y, s ((PRo).letter (CompiledLetter.dualL y)) = s ((PRo).letter y)
  /-- The local entries of the atoms. -/
  qT : Bool × Fin ((withReaders (physTables T R).signature).coupons + (physTables T R).letters) →
    List (LocalEntry mq Rq × Bool)
  /-- The cell program. -/
  tabQ : Program (Fin (Fintype.card J₀) × (Fin Rq × Fin ((withReaders (physTables T R).signature).coupons +
      (physTables T R).letters) × ConfigL D (1 + 2 * Lf.period)))
    (Fin mq × ZMod 2) (cellLAtBits Rq ((withReaders (physTables T R).signature).coupons + (physTables T R).letters) D
      (1 + 2 * Lf.period) (Fintype.card J₀))
    (prodBitEncoding (finBitEncoding mq) zBits)
  /-- The cells of the local entries. -/
  qCellF : Bool → Fin ((withReaders (physTables T R).signature).coupons + (physTables T R).letters) → Config D → J₀ →
    LabVal D (1 + 2 * Lf.period) → LabVal D (1 + 2 * Lf.period) → QLocal
  /-- The offset program. -/
  offQ : Program ((Fin (Fintype.card J₀) × (List (Fin D) × List (Fin D))) ×
      QCode (withReaders (physTables T R).signature).coupons (physTables T R).letters
        (1 + 2 * Lf.period)) (List (Option (Fin 2)))
    (prodBitEncoding (prodBitEncoding (finBitEncoding (Fintype.card J₀)) (tuplesBits D))
      (qCodeEnc (withReaders (physTables T R).signature).coupons (physTables T R).letters
        (1 + 2 * Lf.period))) qOffBits
  /-- The pin program. -/
  pinQ : Program ((Fin (Fintype.card J₀) × (List (Fin D) × List (Fin D))) ×
      QCode (withReaders (physTables T R).signature).coupons (physTables T R).letters
        (1 + 2 * Lf.period)) (Option (Fin 2))
    (prodBitEncoding (prodBitEncoding (finBitEncoding (Fintype.card J₀)) (tuplesBits D))
      (qCodeEnc (withReaders (physTables T R).signature).coupons (physTables T R).letters
        (1 + 2 * Lf.period))) (optionBitEncoding (finBitEncoding 2))
  /-- The exponent cells of the codes of the local entries. -/
  χK : Bool → Fin ((withReaders (physTables T R).signature).coupons + (physTables T R).letters) → List (ZMod 2)
  /-- A square root of `-1`. -/
  ιq : R.L.K
  hι : ιq ^ 2 = -1
  DtC : ∀ G, ∀ j (g : Group Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)), (PGr G)[j]? = some g →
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
      (fun o => χK o.1 o.2.1) ιq (Fintype.equivFin J₀ x) (List.ofFn a, List.ofFn b)
      (qCmpExpr PRo ((qLegXs (l ++ g.role.input ++ r)
          (prefixStateL PRo (stdConfig (PRo).words) (PGr G) j).2.2.1).take g.posOf)
        (((qLegXs (l ++ g.role.input ++ r)
          (prefixStateL PRo (stdConfig (PRo).words) (PGr G) j).2.2.1).drop g.posOf).take g.role.input.length)
        ((l ++ g.role.input ++ r).drop (g.posOf + g.role.input.length))
        (castP rfl (congrArg (List.map (PRo).letter) (qLegXs_split (l ++ g.role.input ++ r) _ _ _))
          (decorateL (compiledRefsL PRo (stdConfig (PRo).words) (PGr G))
            (compiledReaderRefsL PRo (stdConfig (PRo).words) (PGr G)) (prefixExpr PRo eb) 0 0)))
      (qMatU PRo (physRoleOf T R) tagTr lineR (QBf G) (S.hsupp G) R.σ QCup a b x)
  DtT : ∀ G, ∀ j (w : List (CompiledLetter Lf.period))
    (eb : Expr (physTables T R).signature ([CompiledLetter.even].map (PRo).letter) (w.map (PRo).letter)),
    buildLayers PRo [.even] (((PGr G).take (j + 1)).flatMap (Group.layers (PRo).words)) = some ⟨w, eb⟩ →
    ∀ (a : Fin (tagCount (PEx G)) → Fin D) (x : J₀), QLabelDataV nb codeLetter R.L par Tab tabQ s
      (fun c => qAtomQC qT (qTestOc c)) qTestOc
      (qTabQ (tagSteps tagTr) (codeTrOf lineR) qCellF x (List.ofFn a, List.ofFn a))
        (qOffAt offQ (Fintype.equivFin J₀ x) (List.ofFn a, List.ofFn a))
        (qPinAt pinQ (Fintype.equivFin J₀ x) (List.ofFn a, List.ofFn a))
      (fun o => χK o.1 o.2.1) ιq (Fintype.equivFin J₀ x) (List.ofFn a, List.ofFn a)
      (.comp (PExpr.embedR (decorateL (compiledRefsL PRo (stdConfig (PRo).words) (PGr G))
        (compiledReaderRefsL PRo (stdConfig (PRo).words) (PGr G)) (prefixExpr PRo eb) 0 0))
        (PExpr.reflectR (decorateL (compiledRefsL PRo (stdConfig (PRo).words) (PGr G))
          (compiledReaderRefsL PRo (stdConfig (PRo).words) (PGr G)) (prefixExpr PRo eb) 0 0)))
      (matR C.dQ R.σ (qRefMat PRo (physRoleOf T R) tagTr lineR (List.ofFn a, List.ofFn a)
        ((QBf G) a) (S.hsupp G a) x))
  DtL : ∀ G, ∀ (eb : Expr (physTables T R).signature ([CompiledLetter.even].map (PRo).letter)
      (([] : List (CompiledLetter Lf.period)).map (PRo).letter)),
    buildLayers PRo [.even] ((PGr G).flatMap (Group.layers (PRo).words)) = some ⟨[], eb⟩ →
    ∀ (a b : Fin (tagCount (PEx G)) → Fin D) (x : J₀), QLabelDataV nb codeLetter R.L par Tab tabQ s
      (fun c => qAtomQC qT (qCopyOc c)) qCopyOc
      (qTabQ (tagSteps tagTr) (codeTrOf lineR) qCellF x (List.ofFn a, List.ofFn b))
        (qOffAt offQ (Fintype.equivFin J₀ x) (List.ofFn a, List.ofFn b))
        (qPinAt pinQ (Fintype.equivFin J₀ x) (List.ofFn a, List.ofFn b))
      (fun o => χK o.1 o.2.1) ιq (Fintype.equivFin J₀ x) (List.ofFn a, List.ofFn b)
      (.comp (PExpr.embedR (PExpr.copyAt true (decorateL (compiledRefsL PRo (stdConfig (PRo).words) (PGr G))
        (compiledReaderRefsL PRo (stdConfig (PRo).words) (PGr G)) (prefixExpr PRo eb) 0 0)))
        (PExpr.reflectR (PExpr.copyAt false (decorateL (compiledRefsL PRo (stdConfig (PRo).words) (PGr G))
          (compiledReaderRefsL PRo (stdConfig (PRo).words) (PGr G)) (prefixExpr PRo eb) 0 0))))
      (matR C.dQ R.σ (fun c : Bool × RefAtomL (withReaders (physTables T R).signature) (1 + 2 * Lf.period) =>
        cond c.1 (qRefMat PRo (physRoleOf T R) tagTr lineR (List.ofFn b, List.ofFn b) ((QBf G) b) (S.hsupp G b) x c.2)
          (qRefMat PRo (physRoleOf T R) tagTr lineR (List.ofFn a, List.ofFn a) ((QBf G) a) (S.hsupp G a) x c.2)))
  DtTL : ∀ G, ∀ (eb : Expr (physTables T R).signature ([CompiledLetter.even].map (PRo).letter)
      (([] : List (CompiledLetter Lf.period)).map (PRo).letter)),
    buildLayers PRo [.even] ((PGr G).flatMap (Group.layers (PRo).words)) = some ⟨[], eb⟩ →
    ∀ (a : Fin (tagCount (PEx G)) → Fin D) (x : J₀), QLabelDataV nb codeLetter R.L par Tab tabQ s
      (fun c => qAtomQC qT ((false, qLiftAtom c) : QCode _ (physTables T R).letters _))
      (fun c => (false, qLiftAtom c))
      (qTabQ (tagSteps tagTr) (codeTrOf lineR) qCellF x (List.ofFn a, List.ofFn a))
        (qOffAt offQ (Fintype.equivFin J₀ x) (List.ofFn a, List.ofFn a))
        (qPinAt pinQ (Fintype.equivFin J₀ x) (List.ofFn a, List.ofFn a))
      (fun o => χK o.1 o.2.1) ιq (Fintype.equivFin J₀ x) (List.ofFn a, List.ofFn a)
      (decorateL (compiledRefsL PRo (stdConfig (PRo).words) (PGr G))
        (compiledReaderRefsL PRo (stdConfig (PRo).words) (PGr G)) (prefixExpr PRo eb) 0 0)
      (qRefMat PRo (physRoleOf T R) tagTr lineR (List.ofFn a, List.ofFn a) ((QBf G) a) (S.hsupp G a) x)

attribute [local instance] CutQTables.nzR CutQTables.nzT

variable {S}

/-- **The typed record evaluation of type Q of the physical record tables at the cut** (`physFaceEntriesQ` at the gauged code): the readers are the controlled projectors `RQ`, and the readers and grade
controlled
projectors at the readers and the grades the support controls `RQℓ`, which absorb the controlled projectors
(`hAbsQ`); the coordinates `C` of type Q on the live coordinates, with the signed pure cups, the bit
split `S` and the tables `Tb` of type Q are stated on the gauged fibre. -/
theorem nonempty_faceEntries_cutQ
    (Tb : CutQTables T R F Pp gg C₀ O hO RQℓ hRQℓ RQ h_rq gR hgR hzero e tagTr lineR S) (x₀ : J₀)
    (finite : ∀ X Y : Word (PLetter Lf.period),
      (projectiveRay ℂ '' Set.range (F.read' : Diagram F.Gen X Y → _)).Finite)
    (hL₀ : LoopAverage C₀ x₀)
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
      c₁ * Expr.value (pdim PΦ PL) (vecMat w) E () () = c₂) :
    Nonempty (FaceEntries P) := by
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
    C.cupW C.cupW_unit C.hform C.εS C.hwS C.hdualF C.hbits S.hsupp S.hBflag S.hMo Tb.DtC Tb.DtT Tb.DtL Tb.DtTL h4C w hf
    hw htrans10 htrans4⟩

end CutAssemblyQLive

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
