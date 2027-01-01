module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutAssemblyQEntry
public import SymPlGH.Evaluation.Ordinary.Record.Strands.PureCupWeightUnit
public import SymPlGH.Evaluation.Ordinary.Record.Q.QCapLinksQW
public import SymPlGH.Evaluation.Ordinary.Record.RecordAlgEvaluation
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The parts of the typed record evaluation of the physical record tables of type Q

Let the fibre of the physical record tables be a plain palette in a gauge, with a code with the loop average at `x₀`,
the configured data with code legs `physKindG`, with grades and index tuples of type Q of the matrix parts of bit
coordinates on the live coordinates and of every coordinate of the fibre (`QTuplesF`), and at every input and tuple of
tags a family of the atoms vanishing off the tuples of live letters, with a bit split `Sq` of its restriction to the
live coordinates. Let `w` be algebraic entries covered by the
section of the record field with the identities of the fibre tables. Then the tables over the record field with the
entries `w` (`fieldTables`) have the parts of a typed record evaluation of type Q with its entries at the face labels
(`physFaceEntriesQ`):

* (i) the compiled expressions and the scalars of the physical tables, with the value identity
  (`value_eq_fieldTables`);
* (ii) the fibre readings at `x₀` as the family: the record is the average of the closed values of the padded blocks of
  type Q (`physQ_record_avg`, from `physQ_tupleTagged_avg` and the identities of the fibre tables), hence a scaled
  fibre reading (`qBfQ_record_mem`);
* (iv) the averaged entry of the Q values of the template of the last test (`qAvgEntryProgram`, `qLastTestProgram`), from the
  label data of the closed expression at every exterior label (`DtTL`);
* (iii) the data of the cap rule of type Q at the Q tables (`qCapWitnessDataQTW`), at the graded frames of the whole
  fibre with the support `QTuplesF.SpF`.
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

/-- The physical record tables have a letter, the letter of `A`. -/
instance physTables_letters_neZero : NeZero (physTables T R).letters :=
  ⟨fun h => by have := ((physRoles T R).letter .even).isLt; omega⟩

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

include hinj hemb hs hι in
/-- **The Q values of the template of the last test sum to the closed values of the blocks** (Lemma 17.27):
when the decorated closed expression of all the groups has the label data of every exterior label at the local matrices
of the blocks. -/
theorem qValueSumL_lastTestV (groups : List (Group N W))
    (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter) (([] : List (CompiledLetter N)).map ρ.letter))
    (hb : buildLayers ρ [.even] (groups.flatMap (Group.layers ρ.words)) = some ⟨[], eb⟩) (a : Fin kt → Fin D)
    (Dt : ∀ x : J₀, QLabelDataV nb codeLetter L par Tab tabQ s
      (fun c => qAtomQC qT ((false, qLiftAtom c) : QCode _ Tb.letters _)) (fun c => (false, qLiftAtom c))
      (qTabQ (tagSteps tagTr) (codeTrOf lineR) qCellF x (List.ofFn a, List.ofFn a))
      (qOffAt offQ (eJ x) (List.ofFn a, List.ofFn a)) (qPinAt pinQ (eJ x) (List.ofFn a, List.ofFn a))
      (fun o => χK o.1 o.2.1) ιq (eJ x)
      (List.ofFn a, List.ofFn a)
      (decorateL (compiledRefsL ρ (stdConfig ρ.words) groups) (compiledReaderRefsL ρ (stdConfig ρ.words) groups)
        (prefixExpr ρ eb) 0 0)
      (qRefMat ρ roleOf tagTr lineR (List.ofFn a, List.ofFn a) (Bf a) (hsupp a) x)) :
    qValueSumL codeLetter L par Tab _ tabQ (qBitQOf tagTr lineR eJ qCellF offQ pinQ χK ιq) (List.ofFn a, List.ofFn a)
        (qTmpl ρ s nb qT (qLastTestCodes (qPrefixSlots ρ s groups groups.length))) =
      ∑ x : J₀, lvalB (padBlk emb (Bf a)) (decorate (compiledRefs ρ (stdConfig ρ.words) groups) (prefixExpr ρ eb) 0 0)
        (atLabel x, ()) (atLabel x, ()) := by
  have hb' : buildLayers ρ [.even] ((groups.take groups.length).flatMap (Group.layers ρ.words)) = some ⟨[], eb⟩ := by
    rw [List.take_length]; exact hb
  rw [qTestLast_eq ρ s nb hs qT groups eb hb,
    qValueSumL_of_reads codeLetter L par Tab _ tabQ (qBitQOf tagTr lineR eJ qCellF offQ pinQ χK ιq) eJ _ _
      (qReads_testLastV (ρ := ρ) (roleOf := roleOf) (tagTr := tagTr) (lineR := lineR) (eJ := eJ) (emb := emb)
        (Mo := fun t => padBlk emb (Bf t)) (Bf := Bf) (hsupp := hsupp) (codeLetter := codeLetter) (par := par)
        (Tab := Tab) (s := s) (nb := nb) (qT := qT) (tabQ := tabQ) (qCellF := qCellF) (offQ := offQ)
        (pinQ := pinQ) (χK := χK) (ιq := ιq)
        (cfg := stdConfig ρ.words) hinj hemb (fun _ => rfl) hι groups eb hb a Dt),
    lvalB_prefix_forget ρ (stdConfig ρ.words) (padBlk emb (Bf a)) groups groups.length eb hb']

include hinj hemb hs hι in
/-- **The Q value of the template of the last test at an exterior label is the closed value of the blocks there**. -/
theorem qValueL_lastTestV (groups : List (Group N W))
    (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter) (([] : List (CompiledLetter N)).map ρ.letter))
    (hb : buildLayers ρ [.even] (groups.flatMap (Group.layers ρ.words)) = some ⟨[], eb⟩) (a : Fin kt → Fin D)
    (Dt : ∀ x : J₀, QLabelDataV nb codeLetter L par Tab tabQ s
      (fun c => qAtomQC qT ((false, qLiftAtom c) : QCode _ Tb.letters _)) (fun c => (false, qLiftAtom c))
      (qTabQ (tagSteps tagTr) (codeTrOf lineR) qCellF x (List.ofFn a, List.ofFn a))
      (qOffAt offQ (eJ x) (List.ofFn a, List.ofFn a)) (qPinAt pinQ (eJ x) (List.ofFn a, List.ofFn a))
      (fun o => χK o.1 o.2.1) ιq (eJ x)
      (List.ofFn a, List.ofFn a)
      (decorateL (compiledRefsL ρ (stdConfig ρ.words) groups) (compiledReaderRefsL ρ (stdConfig ρ.words) groups)
        (prefixExpr ρ eb) 0 0)
      (qRefMat ρ roleOf tagTr lineR (List.ofFn a, List.ofFn a) (Bf a) (hsupp a) x)) (x : J₀) :
    qValueL codeLetter L par Tab _ tabQ (qBitQOf tagTr lineR eJ qCellF offQ pinQ χK ιq) (eJ x)
        (List.ofFn a, List.ofFn a) (qTmpl ρ s nb qT (qLastTestCodes (qPrefixSlots ρ s groups groups.length))) =
      lvalB (padBlk emb (Bf a)) (decorate (compiledRefs ρ (stdConfig ρ.words) groups) (prefixExpr ρ eb) 0 0)
        (atLabel x, ()) (atLabel x, ()) := by
  have hb' : buildLayers ρ [.even] ((groups.take groups.length).flatMap (Group.layers ρ.words)) = some ⟨[], eb⟩ := by
    rw [List.take_length]; exact hb
  rw [qTestLast_eq ρ s nb hs qT groups eb hb,
    (qReads_testLastV (ρ := ρ) (roleOf := roleOf) (tagTr := tagTr) (lineR := lineR) (eJ := eJ) (emb := emb)
        (Mo := fun t => padBlk emb (Bf t)) (Bf := Bf) (hsupp := hsupp) (codeLetter := codeLetter) (par := par)
        (Tab := Tab) (s := s) (nb := nb) (qT := qT) (tabQ := tabQ) (qCellF := qCellF) (offQ := offQ)
        (pinQ := pinQ) (χK := χK) (ιq := ιq)
        (cfg := stdConfig ρ.words) hinj hemb (fun _ => rfl) hι groups eb hb a Dt) x,
    lvalB_prefix_forget ρ (stdConfig ρ.words) (padBlk emb (Bf a)) groups groups.length eb hb']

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

include hlive hcov hcovB in
/-- **The record of the tables over the record field is the average of the closed values of the padded blocks of type
Q** (Lemma 17.24): from the average of the fibre tables (`physQ_tupleTagged_avg`), an identity with algebraic right
side, which the entries `w` satisfy (`htrans10`). -/
theorem physQ_record_avg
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
    (w : TableCoord (physTables T R).signature (pdim PΦ PL) D → ℂ)
    (hf : ∀ s, R.L.complexEmbedding (R.f (w s)) = w s) (hw : ∀ a, ∑ i, vecTag w a i = 1)
    (htrans10 : ∀ (E : Expr (physTables T R).signature [] []) {d : ℕ} (t : Fin (tagCount E) → Fin d) (c : ℂ),
      IsAlgebraic ℚ c →
      tupleTagged E (fun ℓ => taggedValue (fun _ => D) (pdim PΦ PL)
        (recMat PΦ (physLetterT T R)
          (couponGen (physLetterT T R) (fun c => RoleParity (physRoleOf T R c)) gR fun c h => (hgR c h).mem)
          (rootScale J₀ PRo)) (recTag PΦ (physLetterT T R) rdF) E ℓ () ()) t = c →
      tupleTagged E (fun ℓ => taggedValue (fun _ => D) (pdim PΦ PL) (vecMat w) (vecTag w) E ℓ () ()) t = c)
    (G : NonemptyConnectedPublicGraphInput)
    (eb : Expr (physTables T R).signature ([CompiledLetter.even].map (PRo).letter)
      (([] : List (CompiledLetter Lf.period)).map (PRo).letter))
    (hb : buildLayers PRo [.even] ((PGr G).flatMap (Group.layers (PRo).words)) = some ⟨[], eb⟩)
    (z : Fin (tagCount (PEx G)) → Fin D) :
    R.L.complexEmbedding ((fieldTables (physTables T R) (pdim PΦ PL) D w R.f hf hw).tupleRecord (d := D)
        ((PEx G) : Expr (physTables T R).signature [] []) z) =
      (Fintype.card J₀ : ℂ)⁻¹ * R.L.complexEmbedding (∑ x : J₀, lvalB (padBlk (qBitEmbK Q.hμ spS) ((PBf G) z))
        (decorate (compiledRefs PRo (stdConfig (PRo).words) (PGr G)) (prefixExpr PRo eb) 0 0)
        (atLabel x, ()) (atLabel x, ())) := by
  rw [tupleRecord_fieldTables]
  refine htrans10 _ z _ ?_ (physQ_tupleTagged_avg T R F Pp gg C O hO RQℓ hRQℓ RGℓ hRGℓ gR hgR hzero rdF rdℓ hrdℓ e Q
    crd spS hlive Sq hcov hcovB hcomp hAbs hAbsG hBlk G eb hb z)
  rw [← map_natCast R.L.complexEmbedding, ← map_inv₀, ← map_mul]
  exact isAlgebraic_complexEmbedding_record R.L _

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

/-- **The decorated closed expression of an input**, at the expression of its layers. -/
def physQExpr (G : NonemptyConnectedPublicGraphInput) :=
  decorate (compiledRefs PRo (stdConfig (PRo).words) (PGr G))
    (prefixExpr PRo (Classical.choose (buildLayers_of_run PRo [.even] [] _ (physGroups_fit T R G)))) 0 0

/-- **The Q value of the template of the last test at an enumerated face label**, costed. -/
def physQFaceProgram : Program (RecordEntryQuery NonemptyConnectedPublicGraphInput D × Fin (Fintype.card J₀)) R.L.K
    (prodBitEncoding (recordEntryQueryBits nonemptyConnectedPublicGraphBits) (finBitEncoding (Fintype.card J₀)))
    R.L.toValueCodecPresentation.bitEncoding :=
  (qValueLProgram codeLetter R.L par Tab _ tabQ (qBitQOf tagTr lineR (Fintype.equivFin J₀) qCellF offQ pinQ χK ιq)).comp
    (((projectSecond (recordEntryQueryBits (d := D) nonemptyConnectedPublicGraphBits)
          (finBitEncoding (Fintype.card J₀))).fanout
        (((projectSecond nonemptyConnectedPublicGraphBits (listBitEncoding (finBitEncoding D))).comp
            (projectFirst (recordEntryQueryBits (d := D) nonemptyConnectedPublicGraphBits)
              (finBitEncoding (Fintype.card J₀)))).fanout
          ((projectSecond nonemptyConnectedPublicGraphBits (listBitEncoding (finBitEncoding D))).comp
            (projectFirst (recordEntryQueryBits (d := D) nonemptyConnectedPublicGraphBits)
              (finBitEncoding (Fintype.card J₀)))))).fanout
      ((qLastTestProgram PRo physRoleCode (publicGroupsProgram mapContourProgram
          (physCharge Lf hdiag scale frt hr₀ hrh₀ hW₀) (fintypeBits _) Lf.toPeriodicLift.period_pos physRoleCode)
          s nb qT).comp
        ((projectFirst nonemptyConnectedPublicGraphBits (listBitEncoding (finBitEncoding D))).comp
          (projectFirst (recordEntryQueryBits (d := D) nonemptyConnectedPublicGraphBits)
            (finBitEncoding (Fintype.card J₀))))))

set_option backward.isDefEq.respectTransparency false in
/-- The program of the face labels reads the Q value of the template of the last test at the label. -/
theorem physQFaceProgram_run_qValueL (G : NonemptyConnectedPublicGraphInput) (z : Fin (tagCount (PEx G)) → Fin D)
    (x : J₀) :
    (physQFaceProgram (T := T) (R := R) (D := D) (tagTr := tagTr) (lineR := lineR) (codeLetter := codeLetter)
        (par := par) (Tab := Tab) (s := s) (nb := nb) (qT := qT) (tabQ := tabQ) (qCellF := qCellF) (offQ := offQ)
        (pinQ := pinQ) (χK := χK) (ιq := ιq)).run ((G, List.ofFn z), Fintype.equivFin J₀ x) =
      qValueL codeLetter R.L par Tab _ tabQ (qBitQOf tagTr lineR (Fintype.equivFin J₀) qCellF offQ pinQ χK ιq)
        (Fintype.equivFin J₀ x) (List.ofFn z, List.ofFn z)
        ((qLastTestProgram PRo physRoleCode (publicGroupsProgram mapContourProgram
          (physCharge Lf hdiag scale frt hr₀ hrh₀ hW₀) (fintypeBits _) Lf.toPeriodicLift.period_pos physRoleCode)
          s nb qT).run G) := by
  simp only [physQFaceProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    qValueLProgram_run]

include hs hι hsupp DtTL in
/-- The Q value of the template of the last test at a face label is the closed value of the padded blocks there. -/
theorem physQ_qValueL_lastTest (G : NonemptyConnectedPublicGraphInput) (z : Fin (tagCount (PEx G)) → Fin D) (x : J₀) :
    qValueL codeLetter R.L par Tab _ tabQ (qBitQOf tagTr lineR (Fintype.equivFin J₀) qCellF offQ pinQ χK ιq)
        (Fintype.equivFin J₀ x) (List.ofFn z, List.ofFn z)
        ((qLastTestProgram PRo physRoleCode (publicGroupsProgram mapContourProgram
          (physCharge Lf hdiag scale frt hr₀ hrh₀ hW₀) (fintypeBits _) Lf.toPeriodicLift.period_pos physRoleCode)
          s nb qT).run G) =
      lvalB (padBlk (qBitEmbK Q.hμ spS) ((PBf G) z)) (physQExpr T R G) (atLabel x, ()) (atLabel x, ()) := by
  have hb := Classical.choose_spec (buildLayers_of_run PRo [.even] [] _ (physGroups_fit T R G))
  rw [qLastTestProgram_run PRo Lf.toPeriodicLift.period_pos physRoleCode physCollect physCode
    (publicGroupsProgram mapContourProgram (physCharge Lf hdiag scale frt hr₀ hrh₀ hW₀) (fintypeBits _)
      Lf.toPeriodicLift.period_pos physRoleCode) (physGroups_run T R)]
  exact qValueL_lastTestV PRo (physRoleOf T R) (physRoles_roleOf_coupon T R) tagTr lineR (Fintype.equivFin J₀)
    (qBitEmbK Q.hμ spS) (qBitEmbK_injective Q.hμ spS Q.pos) (PBf G) (hsupp G) codeLetter par Tab s nb hs qT tabQ
    qCellF offQ pinQ χK ιq hι (PGr G) _ hb z (DtTL G _ hb z) x

include hlive hcov hcovB hcomp hAbs hAbsG hBlk hf hw htrans10 in
/-- **The record of the tables over the record field is the mean of the closed values of the padded blocks of type Q
at the face labels.** -/
theorem physQ_record_eq (G : NonemptyConnectedPublicGraphInput) (z : Fin (tagCount (PEx G)) → Fin D) :
    R.L.complexEmbedding ((fieldTables (physTables T R) (pdim PΦ PL) D w R.f hf hw).tupleRecord (d := D)
        ((PEx G) : Expr (physTables T R).signature [] []) z) =
      (Fintype.card J₀ : ℂ)⁻¹ * ∑ x : J₀, R.L.complexEmbedding
        (lvalB (padBlk (qBitEmbK Q.hμ spS) ((PBf G) z)) (physQExpr T R G) (atLabel x, ()) (atLabel x, ())) := by
  have hb := Classical.choose_spec (buildLayers_of_run PRo [.even] [] _ (physGroups_fit T R G))
  rw [physQ_record_avg T R F Pp gg C O hO RQℓ hRQℓ RGℓ hRGℓ gR hgR hzero rdF rdℓ hrdℓ e Q crd spS Sq hcov hcovB hlive
    hcomp hAbs hAbsG hBlk w hf hw htrans10 G _ hb z, map_sum]
  rfl

set_option maxHeartbeats 930000 in
include hlive hcov hcovB hs hsdT hι x₀ hL finite hcomp hAbs hAbsG hBlk cupW hcupW hform εS hwS hdualF hbits hsupp hBflag
  hMo DtC DtT DtL DtTL h4C w hf hw htrans10 htrans4 in
/-- **The face entries of type Q of the physical record tables**:
the tables over the record field with the entries `w`, the compiled expressions and the scalars with the value
identity; the fibre readings at `x₀`, of which the record is a scaled member; the averaged entry of the template of
the last test; the data of the cap rule of type Q at the Q tables (`qCapWitnessDataQTW`) with the record as the
average of the closed values of the padded blocks of type Q (`physQ_record_avg`); with the entries at the face labels,
the Q values of the template of the last test at the exterior labels, computed by `physQFaceProgram`
(`physQFaceProgram_run_qValueL`, `physQ_qValueL_lastTest`), whose mean is the record (`physQ_record_eq`). -/
def physFaceEntriesQ : FaceEntries P where
  eval := TypedRecordPartsQ.evaluation
    { L := R.L
      ι := R.ι
      tables := fieldTables (physTables T R) (pdim PΦ PL) D w R.f hf hw
      expr G := ((PEx G) : Expr (physTables T R).signature [] [])
      scalar := physScalar T R
      value_eq := value_eq_fieldTables R.ι PRo Lf.toPeriodicLift.period_pos physCollect physCode (physScalar T R) D
        (pdim PΦ PL) w R.f hf hw fun G => htrans4 _ _ _ (isAlgebraic_complexEmbedding_record R.L _)
          (isAlgebraic_complexEmbedding_record R.L _) (h4C G)
      d := D
      hr := fun _ => le_rfl
      family := readingFamily C (R.L.toMatrixValuePresentation D) R.L.complexEmbedding e x₀ O hO
      finite := readingFamily_rays_finite hO finite (D * D)
      member G := qBfQ_record_mem PRo C R.L.complexEmbedding e R.σ R.hσ Q crd spS (fun a => (PKG a).legs)
        (fun a => (PKG a).idx) (fun a => (PKG a).Ψ) (fun a => (PKG a).G) (fun a => (PKG a).G_real)
        (fun a => (PKG a).dec) (hlive G) (Sq G) (hcov G) (hcovB G) hO x₀ hL (PGr G) (physGroups_fit T R G)
        (physKindG_idx_lt T R F Pp gg C O hO RQℓ hRQℓ RGℓ hRGℓ gR hgR hzero rdℓ hrdℓ G) _
        (physQ_record_avg T R F Pp gg C O hO RQℓ hRQℓ RGℓ hRGℓ gR hgR hzero rdF rdℓ hrdℓ e Q crd spS Sq hcov hcovB hlive
          hcomp hAbs hAbsG hBlk w hf hw htrans10 G)
      factor := publicScalarProgram mapContourProgram (physCharge Lf hdiag scale frt hr₀ hrh₀ hW₀) (fintypeBits _)
        Lf.toPeriodicLift.period_pos (1 : R.L.K) (physSingleIn T R) (fun _ => 1)
      factor_eq := physScalar_run T R
      entry := qAvgEntryProgram codeLetter R.L par Tab _ tabQ
        (qBitQOf tagTr lineR (Fintype.equivFin J₀) qCellF offQ pinQ χK ιq) nonemptyConnectedPublicGraphBits
        (qLastTestProgram PRo physRoleCode (publicGroupsProgram mapContourProgram (physCharge Lf hdiag scale frt hr₀ hrh₀ hW₀)
          (fintypeBits _) Lf.toPeriodicLift.period_pos physRoleCode) s nb qT) (Fintype.card J₀ : R.L.K)⁻¹
      entry_eq G z := by
        obtain ⟨eb, hb⟩ := buildLayers_of_run PRo [.even] [] _ (physGroups_fit T R G)
        refine qAvgEntryProgram_eq_of_complex codeLetter R.L par Tab _ tabQ
          (qBitQOf tagTr lineR (Fintype.equivFin J₀) qCellF offQ pinQ χK ιq) nonemptyConnectedPublicGraphBits _
          (Fintype.card J₀) G (List.ofFn z) _ _ ?_
          (physQ_record_avg T R F Pp gg C O hO RQℓ hRQℓ RGℓ hRGℓ gR hgR hzero rdF rdℓ hrdℓ e Q crd spS Sq hcov hcovB
            hlive
            hcomp hAbs hAbsG hBlk w hf hw htrans10 G eb hb z)
        rw [qLastTestProgram_run PRo Lf.toPeriodicLift.period_pos physRoleCode physCollect physCode _ (physGroups_run T R)]
        exact qValueSumL_lastTestV PRo (physRoleOf T R) (physRoles_roleOf_coupon T R) tagTr lineR (Fintype.equivFin J₀)
          (qBitEmbK Q.hμ spS) (qBitEmbK_injective Q.hμ spS Q.pos)
          (PBf G) (hsupp G) codeLetter par Tab s nb hs qT tabQ qCellF offQ pinQ χK ιq hι (PGr G) eb hb z (DtTL G eb hb
            z)
      witness := qCapWitnessDataQTW (ρ := PRo) (roleOf := physRoleOf T R) (hinj := physRoles_roleOf_coupon T R) (Cf :=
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
          hcomp hAbs hAbsG hBlk w hf hw htrans10) DtC DtT DtL DtTL ⟨x₀⟩ }
  Λ := J₀
  nJ := Fintype.card J₀
  eJ := Fintype.equivFin J₀
  n := _
  A := _
  inp := _
  out := _
  dim := _
  K' := R.L.K
  κ := R.L.complexEmbedding
  pexpr G := physQExpr T R G
  blk G z := padBlk (qBitEmbK Q.hμ spS) ((PBf G) z)
  faceProgram := physQFaceProgram (D := D) T R tagTr lineR codeLetter par Tab s nb qT tabQ qCellF offQ pinQ χK ιq
  faceProgram_eq G z x := congrArg R.L.complexEmbedding
    ((physQFaceProgram_run_qValueL (D := D) T R tagTr lineR codeLetter par Tab s nb qT tabQ qCellF offQ pinQ χK ιq G z
      x).trans
      (physQ_qValueL_lastTest (D := D) T R F Pp gg C O hO RQℓ hRQℓ RGℓ hRGℓ gR hgR hzero rdℓ hrdℓ e Q crd spS Sq tagTr
        lineR
        codeLetter par Tab s nb hs qT tabQ qCellF offQ pinQ χK ιq hι hsupp DtTL G z x))
  record_eq G z := physQ_record_eq (D := D) T R F Pp gg C O hO RQℓ hRQℓ RGℓ hRGℓ gR hgR hzero rdF rdℓ hrdℓ e Q crd spS
    Sq hcov
    hcovB hlive hcomp hAbs hAbsG hBlk w hf hw htrans10 G z

end CutAssemblyQParts

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
