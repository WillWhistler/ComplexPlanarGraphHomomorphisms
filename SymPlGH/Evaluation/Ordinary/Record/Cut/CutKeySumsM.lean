module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutAssemblyM
public import SymPlGH.Evaluation.Ordinary.Record.PhysKeySums
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation
public import SymPlGH.Evaluation.Ordinary.Record.Notation

/-!
# The parity sums of the keyed blocks at the cut from the facts of the record

See Lemma 17.27.

From the facts of the record at the cut stated in the coordinates of the palette, as for the typed record evaluation
(`nonempty_evaluation_cutM`), the projectors of the tags of a typed `X` and the families of the readers have the
supports, labels and commutations of the gauge, and with the parity laws of the coordinates the keyed blocks have
constant parity sums (`cutKeySumFacts_cutM`, from `physKeySumFacts_gaugeM`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry LabelProp Strand CodeLegs
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity)
open SymPlGH.OrderedCoordinateMatrix Matrix
open SymPlGH.Algebra.Super (gradingOp sgn)
open scoped Matrix Kronecker

namespace Ribbon

section CutKeySumsM

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0}
  (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable (F : Alphabet (PLetter Lf.period))
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {line neutral evenSort : PLetter Lf.period → Prop}
  {reader : ∀ W : Word (PLetter Lf.period), Set (Mat F.dim W W)}
  {Rg : RegularFibre F J₀} (Pp : PlainPalette Rg line neutral evenSort reader) (gg : FibreGauge Rg)
  {Dp : ℕ} (C₀ : CodeFibre Pp.fibre Dp) (O : CodeOps F)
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
  {Gl : Type} [CommGroup Gl] [Fintype Gl] [DecidableEq Gl] (tagTr : Fin D → Gl) [MulAction Gl J₀]
  (lineR : LineLetter Lf.period → Equiv.Perm J₀) (trXL : Bool → J₀ → J₀ → Gl)
  {Gy : PLetter Lf.period → Type} [∀ y, Fintype (Gy y)] [∀ y, DecidableEq (Gy y)]
  (Tf : ∀ y, Gy y → ∀ a b, Matrix (Rg.Idx (.letter y) a b) (Rg.Idx (.letter y) a b) ℂ)
  {M : PLetter Lf.period → ℕ} (grOf : ∀ y, Gy y → Gl) (tagged : PLetter Lf.period → Prop)
  (fam : ∀ y (l l' : J₀), Rg.Idx (.letter y) l l' → Gy y)
  (mult : ∀ y (l l' : J₀), Rg.Idx (.letter y) l l' → Fin (M y))
  (tagIx : ∀ x : Fin (physTables T R).letters, Fin D → Gy (someL (physLetterT T R) x))
  {n : ℕ} [NeZero n]
  (enc : ∀ x : Fin (physTables T R).letters,
    J₀ × J₀ × Gy (someL (physLetterT T R) x) × Fin (M (someL (physLetterT T R) x)) ↪ Fin n)
  (H : GaugeTags (physRoles T R) tagTr lineR trXL Pp gg (physLetterT T R) Tf grOf tagged fam mult tagIx)
  {sd : ℕ} [NeZero sd] (crd : Gl × Fin n ↪ Fin sd)
  {B K : ℕ} {Blk : Type} [DecidableEq Blk]
  (rowI colI : ∀ y (l l' : J₀), Rg.Idx (.letter y) l l' → Fin B)
  (blkX : ∀ y (l l' : J₀), Rg.Idx (.letter y) l l' → Blk × Blk)
  (multX : ∀ y (l l' : J₀), Rg.Idx (.letter y) l l' → Fin K)
  (liveI : ∀ y (l l' : J₀), Rg.Idx (.letter y) l l' → Bool)
  (encA : ∀ x : Fin (physTables T R).letters, J₀ × Gy (someL (physLetterT T R) x) × Fin B ↪ Fin n)
  (encE : CutXSlot J₀ Blk B ↪ Fin n) (encX : J₀ × J₀ × (Blk × Blk) × Fin K ↪ Fin n)
  (ιA : ∀ y, Gy y → Gy y)
  (ML MR : ∀ y : PLetter Lf.period, Blk → Fin B → Fin B → ∀ a b : J₀,
    Matrix (Rg.Idx (.letter y) a b) (Rg.Idx (.letter y) a b) ℂ)

open scoped Notation.PΦ Notation.PC SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PL_q Notation.PRo
  Notation.PtX_PPt_etc Notation.RdF_2

variable (hexM : ∀ x, ActsT PRo x → ∀ (l l' : J₀) (c : Rg.Idx (.letter (PL x)) l l') (r q : Fin B),
    liveI _ l l' c = true → ∃ c', liveI _ l l' c' = true ∧ fam _ l l' c' = fam _ l l' c ∧
      blkX _ l l' c' = blkX _ l l' c ∧ multX _ l l' c' = multX _ l l' c ∧ rowI _ l l' c' = r ∧ colI _ l l' c' = q)
  (hinjA : ∀ (l l' : J₀) (i j : Rg.Idx (.letter (PL ((PRo).letter .even))) l l'), fam _ l l' i = fam _ l l' j →
    rowI _ l l' i = rowI _ l l' j → colI _ l l' i = colI _ l l' j → i = j)
  (hinjX : ∀ (b : Bool) (l l' : J₀) (i j : Rg.Idx (.letter (PL ((PRo).letter (.odd b)))) l l'),
    blkX _ l l' i = blkX _ l l' j → rowI _ l l' i = rowI _ l l' j → colI _ l l' i = colI _ l l' j →
    multX _ l l' i = multX _ l l' j → i = j)
  (hL : ∀ x, ActsT PRo x → ∀ (i : Blk) (r s : Fin B) (a b : J₀),
    gg.U (.letter (PL x)) a b * ML (PL x) i r s a b * (gg.U (.letter (PL x)) a b)ᴴ =
      Matrix.of fun c' c => if liveI _ a b c = true ∧ (blkX _ a b c).1 = i ∧ rowI _ a b c = s ∧
        liveI _ a b c' = true ∧ fam _ a b c' = fam _ a b c ∧ blkX _ a b c' = blkX _ a b c ∧
        multX _ a b c' = multX _ a b c ∧ colI _ a b c' = colI _ a b c ∧ rowI _ a b c' = r then 1 else 0)
  (hR : ∀ x, ActsT PRo x → ∀ (i : Blk) (r s : Fin B) (a b : J₀),
    gg.U (.letter (PL x)) a b * MR (PL x) i r s a b * (gg.U (.letter (PL x)) a b)ᴴ =
      Matrix.of fun c' c => if liveI _ a b c = true ∧ (blkX _ a b c).2 = i ∧ colI _ a b c = r ∧
        liveI _ a b c' = true ∧ fam _ a b c' = fam _ a b c ∧ blkX _ a b c' = blkX _ a b c ∧
        multX _ a b c' = multX _ a b c ∧ rowI _ a b c' = rowI _ a b c ∧ colI _ a b c' = s then 1 else 0)

open scoped SymPlGH.Evaluation.Ordinary.TypedRecord.Notation.MFr_MTup Notation.CorrM Notation.PSig

include hzero hexM hinjA hinjX hL hR in
/-- **The keyed blocks at the cut with matrix indices have constant parity sums** (Lemma 17.27) from the facts of the
record in the coordinates of the palette, as for `nonempty_evaluation_cutM`, and the parity laws: the coupon maps of
the root and the counit emit or see the two units of `A` alike (`hmRoot`, `hmCounit`), the coupon families commute
with the parity of the coordinates in Kronecker coordinates (`hΨ`), whose difference from the slot parity depends on
`A` only on the labels and the tag and elsewhere only on the labels (`hΓA`, `hΓo`), and the families of the readers of
a typed `X` commute with it (`hrdXΓ`). -/
theorem cutKeySumFacts_cutM [Fintype Blk] (hO : OpsLiteral C₀ O)
    (hRQA : ∀ (x : Fin (physTables T R).letters) (v : Fin D) (b c : J₀), IsSortT PRo x →
      (∀ o, (PRo).letter (.odd o) ≠ x) → codeCompOf C₀ ⟨RQ x, (h_rq x).mem⟩ b c (e v) = Tf (PL x) (tagIx x v) b c)
    (h_rq_al : ∀ (x : Fin (physTables T R).letters) (v : Fin D) (b c : J₀), IsSortT PRo x →
      (∀ o, (PRo).letter (.odd o) ≠ x) → codeCompOf C₀ ⟨RQℓ x, (hRQℓ x).mem⟩ b c (e v) = Tf (PL x) (tagIx x v) b c)
    (h_rq_xl : ∀ (o : Bool) (v : Fin D) (b c : J₀), c ≠ tagTr v • b →
      codeCompOf C₀ ⟨RQℓ ((PRo).letter (.odd o)), (hRQℓ _).mem⟩ b c (e v) = 0)
    (hQL : ∀ (o : Bool) (v : Fin D) (i : Blk) (r s : Fin B) (b c : J₀),
      ML (PL ((PRo).letter (.odd o))) i r s b c * codeCompOf C₀ ⟨RQ ((PRo).letter (.odd o)), (h_rq _).mem⟩ b c (e v) =
        codeCompOf C₀ ⟨RQ ((PRo).letter (.odd o)), (h_rq _).mem⟩ b c (e v) * ML (PL ((PRo).letter (.odd o))) i r s b c)
    (hQR : ∀ (o : Bool) (v : Fin D) (i : Blk) (r s : Fin B) (b c : J₀),
      MR (PL ((PRo).letter (.odd o))) i r s b c * codeCompOf C₀ ⟨RQ ((PRo).letter (.odd o)), (h_rq _).mem⟩ b c (e v) =
        codeCompOf C₀ ⟨RQ ((PRo).letter (.odd o)), (h_rq _).mem⟩ b c (e v) * MR (PL ((PRo).letter (.odd o))) i r s b c)
    (hQLl : ∀ (o : Bool) (v : Fin D) (i : Blk) (r s : Fin B) (b c : J₀),
      ML (PL ((PRo).letter (.odd o))) i r s b c * codeCompOf C₀ ⟨RQℓ ((PRo).letter (.odd o)), (hRQℓ _).mem⟩ b c (e v) =
        codeCompOf C₀ ⟨RQℓ ((PRo).letter (.odd o)), (hRQℓ _).mem⟩ b c (e v) * ML (PL ((PRo).letter (.odd o))) i r s b c)
    (hQRl : ∀ (o : Bool) (v : Fin D) (i : Blk) (r s : Fin B) (b c : J₀),
      MR (PL ((PRo).letter (.odd o))) i r s b c * codeCompOf C₀ ⟨RQℓ ((PRo).letter (.odd o)), (hRQℓ _).mem⟩ b c (e v) =
        codeCompOf C₀ ⟨RQℓ ((PRo).letter (.odd o)), (hRQℓ _).mem⟩ b c (e v) * MR (PL ((PRo).letter (.odd o))) i r s b c)
    (blkXv : Bool → Fin D → Blk × Blk)
    (h_rq_xblkl : ∀ (o : Bool) (v : Fin D) (b c : J₀),
      codeCompOf C₀ ⟨RQℓ ((PRo).letter (.odd o)), (hRQℓ _).mem⟩ b c (e v) =
        (∑ p, ML (PL ((PRo).letter (.odd o))) (blkXv o v).1 p p b c) *
          (∑ q, MR (PL ((PRo).letter (.odd o))) (blkXv o v).2 q q b c) *
            codeCompOf C₀ ⟨RQℓ ((PRo).letter (.odd o)), (hRQℓ _).mem⟩ b c (e v))
    (hmulL : ∀ (o : Bool) (b c : J₀) i p q i' p' q', ML (PL ((PRo).letter (.odd o))) i p q b c *
      ML (PL ((PRo).letter (.odd o))) i' p' q' b c =
        if i = i' ∧ q = p' then ML (PL ((PRo).letter (.odd o))) i p q' b c else 0)
    (hmulR : ∀ (o : Bool) (b c : J₀) i p q i' p' q', MR (PL ((PRo).letter (.odd o))) i p q b c *
      MR (PL ((PRo).letter (.odd o))) i' p' q' b c =
        if i = i' ∧ q' = p then MR (PL ((PRo).letter (.odd o))) i p' q b c else 0)
    (hcommLR : ∀ (o : Bool) (b c : J₀) i p q i' p' q', ML (PL ((PRo).letter (.odd o))) i p q b c *
      MR (PL ((PRo).letter (.odd o))) i' p' q' b c =
        MR (PL ((PRo).letter (.odd o))) i' p' q' b c * ML (PL ((PRo).letter (.odd o))) i p q b c)
    (hAbsQ : ∀ (x : Fin (physTables T R).letters) (v : Fin D) (b c : J₀), IsSortT PRo x →
      codeCompOf C₀ ⟨RQℓ x, (hRQℓ x).mem⟩ b c (e v) * codeCompOf C₀ ⟨RQ x, (h_rq x).mem⟩ b c (e v) =
          codeCompOf C₀ ⟨RQ x, (h_rq x).mem⟩ b c (e v) ∧
        codeCompOf C₀ ⟨RQ x, (h_rq x).mem⟩ b c (e v) * codeCompOf C₀ ⟨RQℓ x, (hRQℓ x).mem⟩ b c (e v) =
          codeCompOf C₀ ⟨RQ x, (h_rq x).mem⟩ b c (e v))
    (hliveA : ∀ (l l' : J₀) (c : Rg.Idx (.letter (PL ((PRo).letter .even))) l l'), liveI _ l l' c = true)
    (PXf : ∀ (o : Bool) (b c : J₀), Matrix (Rg.Idx (.letter (PL ((PRo).letter (.odd o)))) b c)
      (Rg.Idx (.letter (PL ((PRo).letter (.odd o)))) b c) ℂ)
    (hPXlive : ∀ (o : Bool) (b c : J₀), gg.U (.letter (PL ((PRo).letter (.odd o)))) b c * PXf o b c *
        (gg.U (.letter (PL ((PRo).letter (.odd o)))) b c)ᴴ =
      Matrix.diagonal fun i => if liveI _ b c i = true then 1 else 0)
    (hQPXl : ∀ (o : Bool) (v : Fin D) (b c : J₀),
      PXf o b c * codeCompOf C₀ ⟨RQℓ ((PRo).letter (.odd o)), (hRQℓ _).mem⟩ b c (e v) =
          codeCompOf C₀ ⟨RQℓ ((PRo).letter (.odd o)), (hRQℓ _).mem⟩ b c (e v) ∧
        codeCompOf C₀ ⟨RQℓ ((PRo).letter (.odd o)), (hRQℓ _).mem⟩ b c (e v) * PXf o b c =
          codeCompOf C₀ ⟨RQℓ ((PRo).letter (.odd o)), (hRQℓ _).mem⟩ b c (e v))
    (Im : GateImpls Blk B Lf.period J₀) (upar : Blk → Fin B → ZMod 2)
    (parP : ∀ y (a b : J₀), Rg.Idx (.letter y) a b → ZMod 2) (lamL : LineLetter Lf.period → J₀ → ZMod 2)
    (hU : CouponUnitLaws T R F Pp gR hgR ML MR Im upar parP lamL) (wIm : GateKey Lf.period J₀ → Blk → ZMod 2)
    (hIm : ∀ k i r p, upar ((Im.at k).blk i) r ≠ upar i p + wIm k i →
      (Im.at k).W i r p = 0 ∧ (Im.at k).Wi i p r = 0)
    (Γc : ∀ x : Fin (physTables T R).letters, Fin (pdim PΦ PL x) → ZMod 2)
    (hgΓ : ∀ x a b, gg.U (.letter (PL x)) a b * gradingOp (parP (PL x) a b) * (gg.U (.letter (PL x)) a b)ᴴ =
      colBlocks PΦ PL (fun x => gradingOp (Γc x)) x a b)
    (hΓt : ∀ x v, gradingOp (Γc x) * PPt x v = PPt x v * gradingOp (Γc x))
    (parI : Fin n → ZMod 2) (hpE : ∀ l j r, parI (encE (l, j, r)) = upar j r)
    (blkA : Gy (PL ((PRo).letter .even)) → Blk)
    (hblkA : ∀ t, (coreT Pp gg (physLetterT T R) fam blkX multX ((PRo).letter .even) t).2.2.1 =
      (blkA (coreT Pp gg (physLetterT T R) fam blkX multX _ t).2.1,
        blkA (ιA _ (coreT Pp gg (physLetterT T R) fam blkX multX _ t).2.1)))
    (hpA : ∀ l g r, parI (encA ((PRo).letter .even) (l, g, r)) = upar (blkA g) r) (hp0 : parI 0 = 0)
    (hΓX : ∀ b t, Γc ((PRo).letter (.odd b)) t =
      upar ((cutRow PRo Pp gg (physLetterT T R) fam rowI colI blkX multX liveI hexM hinjA hinjX _
        (Or.inr ⟨b, rfl⟩)).blk t)
        ((cutRow PRo Pp gg (physLetterT T R) fam rowI colI blkX multX liveI hexM hinjA hinjX _
        (Or.inr ⟨b, rfl⟩)).idx t) +
      upar ((cutCol PRo Pp gg (physLetterT T R) fam rowI colI blkX multX liveI hexM hinjA hinjX _
        (Or.inr ⟨b, rfl⟩)).blk t)
        ((cutCol PRo Pp gg (physLetterT T R) fam rowI colI blkX multX liveI hexM hinjA hinjX _
        (Or.inr ⟨b, rfl⟩)).idx t) +
      parI (tupT PΦ PL (sOf PRo) MTup ((PRo).letter (.odd b)) t
        ⟨if b then 2 else 1, by have := sOf_odd PRo b; split <;> omega⟩))
    (hBlk : ∀ bw : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀,
      PhysLegLaw T R F O RQℓ gR ((PRo).coupon (.block bw)) 0 ((PRo).words bw).length)
    (hmRoot : ∀ (h : RoleParity (physRoleOf T R ((PRo).coupon .root))) (i : Blk) (p q : Fin B) (a c : J₀),
      shapeAt Pp.fibre PL (fun x => ML (PL x) i p q) ((PSig).output ((PRo).coupon .root)) 0 a c *
          Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c =
        shapeAt Pp.fibre PL (fun x => MR (PL x) i p q) ((PSig).output ((PRo).coupon .root)) 0 a c *
          Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c)
    (hmCounit : ∀ (h : RoleParity (physRoleOf T R ((PRo).coupon .counit))) (i : Blk) (p q : Fin B) (a c : J₀),
      Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c *
          shapeAt Pp.fibre PL (fun x => ML (PL x) i p q) ((PSig).input ((PRo).coupon .counit)) 0 a c =
        Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c *
          shapeAt Pp.fibre PL (fun x => MR (PL x) i p q) ((PSig).input ((PRo).coupon .counit)) 0 a c)
    (hΨ : ∀ (z : List (Fin D)) (k : Fin (PSig).coupons) (r : TagRefs) (a c : J₀),
      (kronAt PΦ PL ((withReaders PSig).output (Fin.castAdd (physTables T R).letters k)) a c)ᴴ *
          posOp ((withReaders PSig).output (Fin.castAdd (physTables T R).letters k)) (gradFam Γc) *
          kronAt PΦ PL ((withReaders PSig).output (Fin.castAdd (physTables T R).letters k)) a c *
          PFam z (Fin.castAdd (physTables T R).letters k, r) a c =
        PFam z (Fin.castAdd (physTables T R).letters k, r) a c *
          ((kronAt PΦ PL ((withReaders PSig).input (Fin.castAdd (physTables T R).letters k)) a c)ᴴ *
            posOp ((withReaders PSig).input (Fin.castAdd (physTables T R).letters k)) (gradFam Γc) *
            kronAt PΦ PL ((withReaders PSig).input (Fin.castAdd (physTables T R).letters k)) a c))
    (hΓA : ∀ t t', coordLabels PΦ PL ((PRo).letter .even) t = coordLabels PΦ PL ((PRo).letter .even) t' →
      (coreT Pp gg (physLetterT T R) fam blkX multX _ t).2.1 =
        (coreT Pp gg (physLetterT T R) fam blkX multX _ t').2.1 →
      CorrM ((PRo).letter .even) t = CorrM ((PRo).letter .even) t')
    (hΓo : ∀ x, x ≠ (PRo).letter .even → (∀ b, x ≠ (PRo).letter (.odd b)) → ∀ t t',
      coordLabels PΦ PL x t = coordLabels PΦ PL x t' → CorrM x t = CorrM x t')
    (hrdXΓ : ∀ (o : Bool) (v : Fin D) (b c : J₀),
      colBlocks PΦ PL (fun x => gradingOp (Γc x)) ((PRo).letter (.odd o)) b c * RdF ((PRo).letter (.odd o)) v b c =
        RdF ((PRo).letter (.odd o)) v b c * colBlocks PΦ PL (fun x => gradingOp (Γc x)) ((PRo).letter (.odd o)) b c) :
    KeySumFacts crd parI PK MFr MTup := by
  have hPj : ∀ {k : ℕ} (z : Fin k → Fin D), physPj T R F PΦ PC RQℓ hRQℓ e z = ptAt PΦ PL PPt (List.ofFn z) :=
    fun z => physPj_gauge T R F Pp gg C₀ RQℓ hRQℓ e tagTr lineR trXL Tf grOf tagged fam mult tagIx H h_rq_al z
  have hPgj : ∀ {k : ℕ} (z : Fin k → Fin D) (t : ℕ),
      physPj T R F PΦ PC RQℓ hRQℓ e z ((PRo).letter .even) t = ptAt PΦ PL PPt (List.ofFn z) ((PRo).letter .even) t :=
    fun z t => by rw [hPj z]
  have hptX : ∀ b v s, InSupp (PtX ((PRo).letter (.odd b)) v) s →
      (coordLabels PΦ PL ((PRo).letter (.odd b)) s).2 = tagTr v • (coordLabels PΦ PL ((PRo).letter (.odd b)) s).1 :=
    fun b v s hs => physPtX_supp T R F Pp gg C₀ RQℓ hRQℓ e tagTr h_rq_xl b v s hs
  have hptXl : ∀ b v s s', PtX ((PRo).letter (.odd b)) v s s' ≠ 0 →
      coordLabels PΦ PL ((PRo).letter (.odd b)) s = coordLabels PΦ PL ((PRo).letter (.odd b)) s' :=
    fun b v s s' h => physPtX_labels T R F Pp gg C₀ RQℓ hRQℓ e _ v s s' h
  have hXr := physPtX_cutRow_comm T R F Pp gg C₀ RQℓ hRQℓ e fam rowI colI blkX multX liveI ML hexM hinjA hinjX hL
    hQLl
  have hXc := physPtX_cutCol_comm T R F Pp gg C₀ RQℓ hRQℓ e fam rowI colI blkX multX liveI MR hexM hinjA hinjX hR
    hQRl
  have hptXblk : ∀ b v s, InSupp (PtX ((PRo).letter (.odd b)) v) s →
      (coreT Pp gg (physLetterT T R) fam blkX multX _ s).2.2.1 = blkXv b v := fun b v s hs =>
    (cfgBlk_of_tags (hL := hL) (hR := hR) (blkXv := blkXv) (hmulL := hmulL) (hmulR := hmulR) (hcomm := hcommLR)
      (hblk := h_rq_xblkl) (hQL := hQLl) (hQR := hQRl) (hs := hs)).2
  -- the readers of a typed `X` and their supports vanish off the live coordinates in the gauge
  have hQPX : ∀ (o : Bool) (v : Fin D) (b c : J₀),
      PXf o b c * codeCompOf C₀ ⟨RQ ((PRo).letter (.odd o)), (h_rq _).mem⟩ b c (e v) =
          codeCompOf C₀ ⟨RQ ((PRo).letter (.odd o)), (h_rq _).mem⟩ b c (e v) ∧
        codeCompOf C₀ ⟨RQ ((PRo).letter (.odd o)), (h_rq _).mem⟩ b c (e v) * PXf o b c =
          codeCompOf C₀ ⟨RQ ((PRo).letter (.odd o)), (h_rq _).mem⟩ b c (e v) := fun o v b c => by
    obtain ⟨h1, h2⟩ := hAbsQ ((PRo).letter (.odd o)) v b c (isSortT_odd PRo o)
    obtain ⟨p1, p2⟩ := hQPXl o v b c
    constructor
    · rw [← h1, ← Matrix.mul_assoc, p1]
    · rw [← h2, Matrix.mul_assoc, p2]
  have hGQ : ∀ (o : Bool) (v : Fin D) (b c : J₀),
      Matrix.diagonal (fun i => if liveI (PL ((PRo).letter (.odd o))) b c i = true then (1 : ℂ) else 0) *
          codeCompOf PC ⟨RQ ((PRo).letter (.odd o)), (h_rq _).mem⟩ b c (e v) =
        codeCompOf PC ⟨RQ ((PRo).letter (.odd o)), (h_rq _).mem⟩ b c (e v) ∧
      codeCompOf PC ⟨RQ ((PRo).letter (.odd o)), (h_rq _).mem⟩ b c (e v) *
          Matrix.diagonal (fun i => if liveI (PL ((PRo).letter (.odd o))) b c i = true then (1 : ℂ) else 0) =
        codeCompOf PC ⟨RQ ((PRo).letter (.odd o)), (h_rq _).mem⟩ b c (e v) := fun o v b c => by
    rw [codeCompOf_gauge, ← hPXlive o b c]
    exact conj_absorb _ _ _ (gg.U_unitary _ b c).1 (hQPX o v b c).1 (hQPX o v b c).2
  have hGl : ∀ (o : Bool) (v : Fin D) (b c : J₀),
      Matrix.diagonal (fun i => if liveI (PL ((PRo).letter (.odd o))) b c i = true then (1 : ℂ) else 0) *
          codeCompOf PC ⟨RQℓ ((PRo).letter (.odd o)), (hRQℓ _).mem⟩ b c (e v) =
        codeCompOf PC ⟨RQℓ ((PRo).letter (.odd o)), (hRQℓ _).mem⟩ b c (e v) ∧
      codeCompOf PC ⟨RQℓ ((PRo).letter (.odd o)), (hRQℓ _).mem⟩ b c (e v) *
          Matrix.diagonal (fun i => if liveI (PL ((PRo).letter (.odd o))) b c i = true then (1 : ℂ) else 0) =
        codeCompOf PC ⟨RQℓ ((PRo).letter (.odd o)), (hRQℓ _).mem⟩ b c (e v) := fun o v b c => by
    rw [codeCompOf_gauge, ← hPXlive o b c]
    exact conj_absorb _ _ _ (gg.U_unitary _ b c).1 (hQPXl o v b c).1 (hQPXl o v b c).2
  have hptXlive : ∀ b v s, InSupp (PtX ((PRo).letter (.odd b)) v) s →
      liveT Pp gg (physLetterT T R) liveI ((PRo).letter (.odd b)) s = true := fun b v s hs => by
    rw [physPtX_eq T R F Pp gg C₀ RQℓ hRQℓ e _ (isSortT_odd PRo b) v] at hs
    have hD : ∀ (b' c : J₀) (i j : Rg.Idx (.letter (PL ((PRo).letter (.odd b)))) b' c),
        codeCompOf PC ⟨RQℓ ((PRo).letter (.odd b)), (hRQℓ _).mem⟩ b' c (e v) i j ≠ 0 →
          liveI _ b' c i = true ∧ liveI _ b' c j = true := fun b' c i j h =>
      live_of_absorb _ _ (hGl b v b' c).1 (hGl b v b' c).2 i j h
    obtain ⟨s', h | h⟩ := hs
    · exact (readerKron_listEndFib_live T R F Pp gg liveI _
        (fun b' c => codeCompOf PC ⟨RQℓ ((PRo).letter (.odd b)), (hRQℓ _).mem⟩ b' c (e v)) hD s s' h).1
    · exact (readerKron_listEndFib_live T R F Pp gg liveI _
        (fun b' c => codeCompOf PC ⟨RQℓ ((PRo).letter (.odd b)), (hRQℓ _).mem⟩ b' c (e v)) hD s' s h).2
  have hrdXlive : ∀ (o : Bool) (v : Fin D) (b c : J₀) (i j : Rg.Idx (.letter (PL ((PRo).letter (.odd o)))) b c),
      codeCompOf PC ⟨RQ ((PRo).letter (.odd o)), (h_rq _).mem⟩ b c (e v) i j ≠ 0 →
        liveI _ b c i = true ∧ liveI _ b c j = true := fun o v b c i j h =>
    live_of_absorb _ _ (hGQ o v b c).1 (hGQ o v b c).2 i j h
  have hrdA : ∀ (x : Fin (physTables T R).letters) (v : Fin D) (b c : J₀), IsSortT PRo x →
      (∀ o, (PRo).letter (.odd o) ≠ x) → RdF x v b c = gaugeRd gg (physLetterT T R) Tf tagIx x v b c :=
    fun x v b c hx hX => physRdF_gauge T R F Pp gg C₀ RQ h_rq e Tf tagIx hRQA x v b c hx hX
  have hrdXL : ∀ (o : Bool) (v : Fin D) (i : Blk) (r s : Fin B) (b c : J₀),
      gUnits gg (physLetterT T R) ML i r s ((PRo).letter (.odd o)) b c * RdF ((PRo).letter (.odd o)) v b c =
        RdF ((PRo).letter (.odd o)) v b c * gUnits gg (physLetterT T R) ML i r s ((PRo).letter (.odd o)) b c :=
    fun o v i r s b c => by
      show _ * codeCompOf PC _ b c (e v) = codeCompOf PC _ b c (e v) * _
      rw [codeCompOf_gauge]
      exact conj_comm_of_comm _ _ _ (gg.U_unitary _ b c).1 (hQL o v i r s b c)
  have hrdXR : ∀ (o : Bool) (v : Fin D) (i : Blk) (r s : Fin B) (b c : J₀),
      gUnits gg (physLetterT T R) MR i r s ((PRo).letter (.odd o)) b c * RdF ((PRo).letter (.odd o)) v b c =
        RdF ((PRo).letter (.odd o)) v b c * gUnits gg (physLetterT T R) MR i r s ((PRo).letter (.odd o)) b c :=
    fun o v i r s b c => by
      show _ * codeCompOf PC _ b c (e v) = codeCompOf PC _ b c (e v) * _
      rw [codeCompOf_gauge]
      exact conj_comm_of_comm _ _ _ (gg.U_unitary _ b c).1 (hQR o v i r s b c)
  exact physKeySumFacts_gaugeM (T := T) (R := R) (F := F) (Pp := Pp) (gg := gg) (C := PC) (O := O)
    (RGℓ := RQℓ) (hRGℓ := hRQℓ) (gR := gR) (hgR := hgR) (hzero := hzero) (rdF := RdF) (e := e) (tagTr := tagTr)
    (lineR := lineR) (trXL := trXL) (Tf := Tf) (grOf := grOf) (tagged := tagged) (fam := fam) (mult := mult)
    (tagIx := tagIx) (enc := enc) (ptX := PtX) (H := H) (crd := crd) (rowI := rowI) (colI := colI) (blkX := blkX)
    (multX := multX) (liveI := liveI) (encA := encA) (encE := encE) (encX := encX) (ιA := ιA) (ML := ML) (MR := MR)
    (hexM := hexM) (hinjA := hinjA) (hinjX := hinjX) (hL := hL) (hR := hR) (hliveA := fun _ => hliveA _ _ _)
    (hptXlive := hptXlive) (hO := hO.gauge) (hPgj := hPgj) (hptX := hptX) (hptXl := hptXl) (hXr := hXr)
    (hXc := hXc) (blkXv := blkXv) (hptXblk := hptXblk) (Im := Im) (upar := upar) (parP := parP) (lamL := lamL)
    (hU := hU) (wIm := wIm) (hIm := hIm) (Γc := Γc) (hgΓ := hgΓ) (hΓt := hΓt) (parI := parI) (hpE := hpE)
    (blkA := blkA) (hblkA := hblkA)
    (hpA := hpA) (hp0 := hp0) (hΓX := hΓX) (hBlk := hBlk) (hmRoot := hmRoot) (hmCounit := hmCounit) (hΨ := hΨ)
    (hΓA := hΓA) (hΓo := hΓo) (hrdA := hrdA) (hrdXL := hrdXL) (hrdXR := hrdXR) (hrdXΓ := hrdXΓ)
    (hrdXlive := hrdXlive)

end CutKeySumsM

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
