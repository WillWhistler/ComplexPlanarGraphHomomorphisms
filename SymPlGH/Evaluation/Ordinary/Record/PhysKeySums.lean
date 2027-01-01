module

public import SymPlGH.Evaluation.Ordinary.Record.PhysMatrixUnitConds
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CounitCutParity
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CutSlotParTotal
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation
public import SymPlGH.Evaluation.Ordinary.Record.Notation

/-!
# The parity sums of the keyed blocks of the physical record tables at the cut

See Lemma 17.27.

At the cut with matrix indices, the keyed blocks of the tags have constant parity sums at every slot letter
(`KeySumFacts`, `physKeySumFacts_gaugeM`). The guarded roles carry the units of their slots through their coupon maps
(`CouponUnitLaws`), so the letters joining two slots have parity sum zero; their carriers have the total slot parity
of the block, which is constant since the coupon families commute with the parity of the coordinates (`hΨ`) whose
difference from the slot parity is fixed on the ports (`hΓA`, `hΓo`, `cutTot_of_ports`). The root and the counit
emit or see the two units of `A` alike (`hmRoot`, `hmCounit`), so their slot parity is zero. The reader of a letter
joins strands of equal parity: on `A` it is the projector of the tag, on a typed `X` it commutes with the units of its
slots and with the parity of the coordinates (`hrdXΓ`), on a line all strands are even. The line swaps join line
strands only, and the collected blocks keep the strands of their inputs after those of their lines.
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

section PhysKeySums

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
  {Dp : ℕ} (C : CodeFibre (Pp.gauge gg).fibre Dp) (C₀ : CodeFibre Pp.fibre Dp) (O : CodeOps F)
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
  {Gl : Type} [CommGroup Gl] [DecidableEq Gl] (tagTr : Fin D → Gl) [MulAction Gl J₀]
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
  (ptX : ∀ x : Fin (physTables T R).letters, Fin D →
    Matrix (Fin (pdim (Pp.gauge gg).fibre (someL (physLetterT T R)) x))
      (Fin (pdim (Pp.gauge gg).fibre (someL (physLetterT T R)) x)) ℂ)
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

open scoped Notation.PΦ SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PL_q Notation.PRo Notation.PSig
  Notation.PPt SymPlGH.Evaluation.Ordinary.TypedRecord.Notation.PFam SymPlGH.Evaluation.Ordinary.TypedRecord.Notation.PK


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
  (hliveA : ∀ s : Fin (pdim PΦ PL ((PRo).letter .even)),
    liveT Pp gg (physLetterT T R) liveI ((PRo).letter .even) s = true)
  (hptXlive : ∀ b v s, InSupp (ptX ((PRo).letter (.odd b)) v) s →
    liveT Pp gg (physLetterT T R) liveI ((PRo).letter (.odd b)) s = true)

open scoped Notation.CutRowP_CutColP SymPlGH.Evaluation.Ordinary.TypedRecord.Notation.MFr_MTup Notation.HKP_HKPB_etc


set_option hygiene false in
local notation "TOT" => cutTot_of_ports (physRoles T R) (physRoleOf T R) tagTr lineR Pp gg (physLetterT T R) fam mult
  tagIx enc rowI colI blkX multX liveI encA encE encX ιA ptX
  (fun z => physFam T R F gR hgR (PlainPalette.fibre (Pp.gauge gg)) rdF z) hexM hinjA hinjX hptXl
  (gaugePt (physRoles T R) Pp gg (physLetterT T R) fam tagIx ptX) hPgl parI upar hparE hp0 Γc

open scoped Notation.CorrM

set_option hygiene false in
local notation "WOP" k => (withReaders PSig).output (Fin.castAdd (physTables T R).letters ((PRo).coupon k))

set_option hygiene false in
local notation "WIP" k => (withReaders PSig).input (Fin.castAdd (physTables T R).letters ((PRo).coupon k))

include hzero hexM hinjA hinjX hL hR hliveA hptXlive in
set_option maxHeartbeats 600000 in
/-- **The keyed blocks of the physical record tables at the cut with matrix indices have constant parity sums**
(Lemma 17.27): with the parities `parI` of the index slots giving the strands of `A` and the row and column strands
of a typed `X` the parities of their matrix indices (`hpA`, `hpE`) and the index zero parity zero (`hp0`), when the
coupon maps carry the units of their letters (`hU`, `hmRoot`, `hmCounit`) through implementers homogeneous of degrees
(`hIm`), the parity `Γc` of the coordinates is carried by the gauge from the grading of the fibre (`hgΓ`), commutes
with the projectors of the tags (`hΓt`) and with the coupon families in Kronecker coordinates (`hΨ`), is on a typed `X`
the parity of its two indices and its multiplicity slot (`hΓX`) and differs from the slot parity on `A` by a function
of the labels and the tag and elsewhere by a function of the labels (`hΓA`, `hΓo`), and the families of the readers are
the projectors of the tags on `A` (`hrdA`) and on a typed `X` commute with its units and with the parity of the
coordinates and vanish off its live coordinates (`hrdXL`, `hrdXR`, `hrdXΓ`, `hrdXlive`). -/
theorem physKeySumFacts_gaugeM [Fintype Gl] [Fintype Blk] (hO : OpsLiteral C O)
    (hPgj : ∀ {k : ℕ} (z : Fin k → Fin D) (t : ℕ),
      physPj T R F PΦ C RGℓ hRGℓ e z ((PRo).letter .even) t = ptAt PΦ PL PPt (List.ofFn z) ((PRo).letter .even) t)
    (hptX : ∀ b v s, InSupp (ptX ((PRo).letter (.odd b)) v) s →
      (coordLabels PΦ PL ((PRo).letter (.odd b)) s).2 = tagTr v • (coordLabels PΦ PL ((PRo).letter (.odd b)) s).1)
    (hptXl : ∀ b v s s', ptX ((PRo).letter (.odd b)) v s s' ≠ 0 →
      coordLabels PΦ PL ((PRo).letter (.odd b)) s = coordLabels PΦ PL ((PRo).letter (.odd b)) s')
    (hXr : ∀ b v i r s, letterOps (ActsT PRo) CutRowP i r s ((PRo).letter (.odd b)) * ptX ((PRo).letter (.odd b)) v =
      ptX ((PRo).letter (.odd b)) v * letterOps (ActsT PRo) CutRowP i r s ((PRo).letter (.odd b)))
    (hXc : ∀ b v i r s, letterOps (ActsT PRo) CutColP i r s ((PRo).letter (.odd b)) * ptX ((PRo).letter (.odd b)) v =
      ptX ((PRo).letter (.odd b)) v * letterOps (ActsT PRo) CutColP i r s ((PRo).letter (.odd b)))
    (blkXv : Bool → Fin D → Blk × Blk)
    (hptXblk : ∀ b v s, InSupp (ptX ((PRo).letter (.odd b)) v) s →
      (coreT Pp gg (physLetterT T R) fam blkX multX _ s).2.2.1 = blkXv b v)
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
      upar ((CutRowP _ (Or.inr ⟨b, rfl⟩)).blk t) ((CutRowP _ (Or.inr ⟨b, rfl⟩)).idx t) +
      upar ((CutColP _ (Or.inr ⟨b, rfl⟩)).blk t) ((CutColP _ (Or.inr ⟨b, rfl⟩)).idx t) +
        parI (tupT PΦ PL (sOf PRo) MTup ((PRo).letter (.odd b)) t
        ⟨if b then 2 else 1, by have := sOf_odd PRo b; split <;> omega⟩))
    (hBlk : ∀ bw : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀,
      PhysLegLaw T R F O RGℓ gR ((PRo).coupon (.block bw)) 0 ((PRo).words bw).length)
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
    (hrdA : ∀ (x : Fin (physTables T R).letters) (v : Fin D) (b c : J₀), IsSortT PRo x →
      (∀ o, (PRo).letter (.odd o) ≠ x) → rdF x v b c = gaugeRd gg (physLetterT T R) Tf tagIx x v b c)
    (hrdXL : ∀ (o : Bool) (v : Fin D) (i : Blk) (r s : Fin B) (b c : J₀),
      gUnits gg (physLetterT T R) ML i r s ((PRo).letter (.odd o)) b c * rdF ((PRo).letter (.odd o)) v b c =
        rdF ((PRo).letter (.odd o)) v b c * gUnits gg (physLetterT T R) ML i r s ((PRo).letter (.odd o)) b c)
    (hrdXR : ∀ (o : Bool) (v : Fin D) (i : Blk) (r s : Fin B) (b c : J₀),
      gUnits gg (physLetterT T R) MR i r s ((PRo).letter (.odd o)) b c * rdF ((PRo).letter (.odd o)) v b c =
        rdF ((PRo).letter (.odd o)) v b c * gUnits gg (physLetterT T R) MR i r s ((PRo).letter (.odd o)) b c)
    (hrdXΓ : ∀ (o : Bool) (v : Fin D) (b c : J₀),
      colBlocks PΦ PL (fun x => gradingOp (Γc x)) ((PRo).letter (.odd o)) b c * rdF ((PRo).letter (.odd o)) v b c =
        rdF ((PRo).letter (.odd o)) v b c * colBlocks PΦ PL (fun x => gradingOp (Γc x)) ((PRo).letter (.odd o)) b c)
    (hrdXlive : ∀ (o : Bool) (v : Fin D) (b c : J₀) (i j : Rg.Idx (.letter (PL ((PRo).letter (.odd o)))) b c),
      rdF ((PRo).letter (.odd o)) v b c i j ≠ 0 → liveI _ b c i = true ∧ liveI _ b c j = true) :
    KeySumFacts crd parI PK MFr MTup := by
  have TC := cut_tag_coords_m PRo tagTr lineR trXL Pp gg (physLetterT T R) Tf grOf tagged fam mult tagIx enc rowI colI
    blkX multX encA encE encX ιA ptX H hinjA hinjX hptX
  have hPgl := gaugePt_labels PRo Pp gg (physLetterT T R) fam tagIx ptX hptXl
  have hPgR := cutRow_comm_gaugePt PRo Pp gg (physLetterT T R) fam tagIx rowI colI blkX multX liveI ptX hexM hinjA
    hinjX hXr
  have hPgC := cutCol_comm_gaugePt PRo Pp gg (physLetterT T R) fam tagIx rowI colI blkX multX liveI ptX hexM hinjA
    hinjX hXc
  have hparA : ∀ p, parI (encA ((PRo).letter .even) p) = upar (blkA p.2.1) p.2.2 := fun p => hpA p.1 p.2.1 p.2.2
  have hparE : ∀ p, parI (encE p) = upar p.2.1 p.2.2 := fun p => hpE p.1 p.2.1 p.2.2
  have hD := fun k => UnitImpl.implDeg_of_vanish (hIm k)
  have hinj := physRoles_roleOf_coupon T R
  have hnil : ∀ {w : List (Fin (physTables T R).letters)} (_ : w = [])
      (Q : ℕ → ∀ x : Fin (physTables T R).letters, Fin (pdim PΦ PL x) → Prop) (o : WordIdx (pdim PΦ PL) w),
      WordIn Q w o := fun hw _ _ => by subst hw; trivial
  -- the total slot parity of the block of a guarded role from the sets of its ports
  have tot := fun (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)) (τ : Config D) (l : J₀) =>
    TOT k τ l hΓt hΓt (hΨ (cfgList τ) ((PRo).coupon k) refs₀ l (EKP k τ l)) hΓX hΓA hΓo
  refine ⟨?copy, ?split, ?cup, ?cap, ?edge, ?evenField, ?oddField, ?oddLeaf, ?exch, ?counit, ?reader, ?root, ?swap,
    ?block⟩
  case copy =>
    intro v v₁ v₂ l j
    exact (HKP copy_hpM) parI upar blkA hblkA hparA (fun z r a c i p q =>
      ⟨FCm (fun x => MR (PL x) i p q) (fun x => MR (PL x) i p q) 1 0 .copy z r a c (fun h => (hU.copy h a c i p q).1),
      FOut (fun x => MR (PL x) i p q) (fun x => ML (PL x) i p q) 0 1 .copy z r a c
        (fun h => (hU.copy h a c i p q).2)⟩) v v₁ v₂ l
      (tot .copy (v, v₁, v₂) l _ _ _ _ _ _ fun o i h => ports_one_two PRo (physRoleOf T R) tagTr lineR PΦ
        (physLetterT T R) PPt PPt PFam TC .copy _ _ _ (isSortT_even PRo) (copy_input PRo _ rfl)
        (copy_output PRo _ rfl) (v, v₁, v₂) (inPort_first PRo (physRoleOf T R) PPt PPt hinj _ (Or.inl rfl) _)
        (outPort_first PRo (physRoleOf T R) PPt PPt hinj _ (Or.inl rfl) _)
        (outPort_second PRo (physRoleOf T R) PPt PPt hinj _ (Or.inl rfl) _) l o i h) j
  case split =>
    intro b v v₁ v₂ l j
    exact (HKPB split_hpM) parI upar blkA hblkA hparA hparE hp0 b (fun z r a c i p q =>
      ⟨FCm (fun x => ML (PL x) i p q) (fun x => ML (PL x) i p q) 0 0 (.split b)
        z r a c (fun h => (hU.split b h a c i p q).1),
      FCm (fun x => MR (PL x) i p q) (fun x => MR (PL x) i p q) 1 0 (.split b)
        z r a c (fun h => (hU.split b h a c i p q).2.1),
      FOut (fun x => MR (PL x) i p q) (fun x => ML (PL x) i p q) 0 1 (.split b)
        z r a c (fun h => (hU.split b h a c i p q).2.2)⟩) v v₁ v₂ l
      (tot (.split b) (v, v₁, v₂) l _ _ _ _ _ _ fun o i h => ports_one_two PRo (physRoleOf T R) tagTr lineR PΦ
        (physLetterT T R) PPt PPt PFam TC (.split b) _ _ _ (isSortT_odd PRo b) (split_input PRo b)
        (split_output PRo b) (v, v₁, v₂)
        (inPort_first PRo (physRoleOf T R) PPt PPt hinj _ (Or.inr (Or.inl ⟨b, rfl⟩)) _)
        (outPort_first PRo (physRoleOf T R) PPt PPt hinj _ (Or.inr (Or.inl ⟨b, rfl⟩)) _)
        (outPort_second PRo (physRoleOf T R) PPt PPt hinj _ (Or.inr (Or.inl ⟨b, rfl⟩)) _) l o i h) j
  case cup =>
    intro b v v₁ v₂ l j
    exact (HKPB cup_hpM) parI upar blkA hblkA hparA hparE hp0 b (fun z r a c i p q =>
      ⟨FCm (fun x => ML (PL x) i p q) (fun x => ML (PL x) i p q) 0 0 (.cup b)
        z r a c (fun h => (hU.cup b h a c i p q).1),
      FCm (fun x => MR (PL x) i p q) (fun x => MR (PL x) i p q) 1 0 (.cup b)
        z r a c (fun h => (hU.cup b h a c i p q).2.1),
      FOut (fun x => MR (PL x) i p q) (fun x => ML (PL x) i p q) 0 1 (.cup b)
        z r a c (fun h => (hU.cup b h a c i p q).2.2)⟩) v v₁ v₂ l
      (tot (.cup b) (v, v₁, v₂) l _ _ _ _ _ _ fun o i h => ports_one_two PRo (physRoleOf T R) tagTr lineR PΦ
        (physLetterT T R) PPt PPt PFam TC (.cup b) _ _ _ (isSortT_odd PRo b) (cup_input PRo b)
        (cup_output PRo b) (v, v₁, v₂)
        (inPort_first PRo (physRoleOf T R) PPt PPt hinj _ (Or.inr (Or.inr (Or.inl ⟨b, rfl⟩))) _)
        (outPort_first PRo (physRoleOf T R) PPt PPt hinj _ (Or.inr (Or.inr (Or.inl ⟨b, rfl⟩))) _)
        (outPort_second PRo (physRoleOf T R) PPt PPt hinj _ (Or.inr (Or.inr ⟨b, rfl⟩)) _) l o i h) j
  case cap =>
    intro b v v₁ v₂ l j
    exact (HKPB cap_hpM) parI upar hparE hp0 b (fun z r a c i p q =>
      ⟨FIn (fun x => MR (PL x) i p q) (fun x => ML (PL x) i p q) 0 1 (.cap b)
        z r a c (fun h => (hU.cap b h a c i p q).1),
      FIn (fun x => ML (PL x) i p q) (fun x => MR (PL x) i p q) 0 1 (.cap b)
        z r a c (fun h => (hU.cap b h a c i p q).2)⟩) v v₁ v₂ l
      (tot (.cap b) (v, v₁, v₂) l _ _ _ _ _ _ fun o i h => cap_portsM PRo (physRoleOf T R) tagTr lineR trXL Pp gg
        (physLetterT T R) Tf grOf tagged fam mult tagIx enc rowI colI blkX multX encA encE encX ιA ptX PFam hinjA
        hinjX hinj H hptX PPt b v v₁ v₂ l o i h) j
  case edge =>
    intro b v v₁ v₂ l j
    exact (HKP edge_hpM) parI upar hparE hp0 b (Im.edgeΨ b l (EKP (.edge b) (v, v₁, v₂) l))
      (Im.edgeΦ b l (EKP (.edge b) (v, v₁, v₂) l)) blkXv hptXblk v v₁ v₂ l Γc hΓt hΓt
      (fun z r i p q => by
        have h1 := FCm (fun x a' b' => sgn (upar i p * (upar i p + upar i q)) •
            (unitConjF (Im.edgeΨ b l (EKP (.edge b) (v, v₁, v₂) l)) ML (PL x) i p q a' b' *
              gradingOp fun s => (upar i p + upar i q) * parP (PL x) a' b' s))
          (fun x => MR (PL x) i q p) 0 0 (.edge b) z r l (EKP (.edge b) (v, v₁, v₂) l)
            (fun h => (hU.edge b h _ _ i p q).1)
        have h2 := FCm (fun x a' b' => sgn (upar i q * (upar i q + upar i p)) •
            (unitConjF (Im.edgeΦ b l (EKP (.edge b) (v, v₁, v₂) l)) MR (PL x) i q p a' b' *
              gradingOp fun s => (upar i q + upar i p) * parP (PL x) a' b' s))
          (fun x => ML (PL x) i p q) 0 0 (.edge b) z r l (EKP (.edge b) (v, v₁, v₂) l)
            (fun h => (hU.edge b h _ _ i q p).2)
        rw [gaugeFam_edge T R F Pp gg parP Γc hgΓ] at h1 h2
        exact ⟨h1, h2⟩)
      (wIm (.inl (b, l, EKP (.edge b) (v, v₁, v₂) l))) (wIm (.inr (.inl (b, l, EKP (.edge b) (v, v₁, v₂) l))))
      (hD (.inl (b, l, EKP (.edge b) (v, v₁, v₂) l))) (hD (.inr (.inl (b, l, EKP (.edge b) (v, v₁, v₂) l))))
      (tot (.edge b) (v, v₁, v₂) l _ _ _ _ _ _ fun o i h => ports_one_one PRo (physRoleOf T R) tagTr lineR PΦ
        (physLetterT T R) PPt PPt PFam (.edge b) _ _ (edge_input PRo b) (edge_output PRo b) (v, v₁, v₂)
        (inPort_first PRo (physRoleOf T R) PPt PPt hinj _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨b, rfl⟩)))) _)
        (outPort_first PRo (physRoleOf T R) PPt PPt hinj _ (Or.inr (Or.inr (Or.inr ⟨b, rfl⟩))) _) l o i h) j
  case evenField =>
    intro r₀ v v₁ v₂ l j
    exact (HKP evenField_hpM) parI upar blkA hblkA hparA hp0 r₀ (Im.evenFieldL r₀ l (EKP (.evenField r₀) (v, v₁, v₂) l))
      (Im.evenFieldR r₀ l (EKP (.evenField r₀) (v, v₁, v₂) l)) v v₁ v₂ l (lamL (r₀, false) l)
      (fun z r i p q => by
        have h1 := FCm (fun x a' b' => sgn (lamL (r₀, false) l * (upar i p + upar i q)) •
            unitConjF (Im.evenFieldL r₀ l (EKP (.evenField r₀) (v, v₁, v₂) l)) ML (PL x) i p q a' b')
          (fun x => ML (PL x) i p q) 0 1 (.evenField r₀) z r l (EKP (.evenField r₀) (v, v₁, v₂) l)
            (fun h => (hU.evenField r₀ h _ _ i p q).1)
        rw [gaugeFam_line T R F gg] at h1
        exact ⟨h1, FCm (fun x => unitConjF (Im.evenFieldR r₀ l (EKP (.evenField r₀) (v, v₁, v₂) l)) MR (PL x) i p q)
          (fun x => MR (PL x) i p q) 0 1 (.evenField r₀) z r l (EKP (.evenField r₀) (v, v₁, v₂) l)
            (fun h => (hU.evenField r₀ h _ _ i p q).2)⟩)
      (wIm (.inr (.inr (.inr (.inr (.inl (r₀, l, EKP (.evenField r₀) (v, v₁, v₂) l)))))))
      (wIm (.inr (.inr (.inr (.inr (.inr (.inl (r₀, l, EKP (.evenField r₀) (v, v₁, v₂) l))))))))
      (hD (.inr (.inr (.inr (.inr (.inl (r₀, l, EKP (.evenField r₀) (v, v₁, v₂) l)))))))
      (hD (.inr (.inr (.inr (.inr (.inr (.inl (r₀, l, EKP (.evenField r₀) (v, v₁, v₂) l)))))))) j
  case oddField =>
    intro r₀ b v v₁ v₂ l j
    exact (HKP oddField_hpM) parI upar blkA hblkA hparA hparE hp0 r₀ b (Im.oddFieldL r₀ b l (EKP (.oddField r₀ b)
      (v, v₁, v₂) l))
      (Im.oddFieldR r₀ b l (EKP (.oddField r₀ b) (v, v₁, v₂) l)) blkXv hptXblk v v₁ v₂ l (lamL (r₀, !b) l)
      (fun z r i p q => by
        have h1 := FCm (fun x a' b' => sgn (lamL (r₀, !b) l * (upar i p + upar i q)) •
            unitConjF (Im.oddFieldL r₀ b l (EKP (.oddField r₀ b) (v, v₁, v₂) l)) ML (PL x) i p q a' b')
          (fun x => ML (PL x) i p q) 0 1 (.oddField r₀ b) z r l (EKP (.oddField r₀ b) (v, v₁, v₂) l)
            (fun h => (hU.oddField r₀ b h _ _ i p q).1)
        rw [gaugeFam_line T R F gg] at h1
        exact ⟨h1, FCm (fun x => unitConjF (Im.oddFieldR r₀ b l (EKP (.oddField r₀ b) (v, v₁, v₂) l)) MR (PL x) i p q)
          (fun x => MR (PL x) i p q) 0 1 (.oddField r₀ b) z r l (EKP (.oddField r₀ b) (v, v₁, v₂) l)
            (fun h => (hU.oddField r₀ b h _ _ i p q).2)⟩)
      (wIm (.inr (.inr (.inr (.inr (.inr (.inr (.inl (r₀, b, l, EKP (.oddField r₀ b) (v, v₁, v₂) l)))))))))
      (wIm (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (r₀, b, l, EKP (.oddField r₀ b) (v, v₁, v₂) l))))))))))
      (hD (.inr (.inr (.inr (.inr (.inr (.inr (.inl (r₀, b, l, EKP (.oddField r₀ b) (v, v₁, v₂) l)))))))))
      (hD (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (r₀, b, l, EKP (.oddField r₀ b) (v, v₁, v₂) l))))))))))
      (tot (.oddField r₀ b) (v, v₁, v₂) l _ _ _ _ _ _ fun o i h => ports_line_one PRo (physRoleOf T R) tagTr lineR PΦ
        (physLetterT T R) PPt PPt PFam H.lines (.oddField r₀ b) (r₀, !b) _ _ (by exact oddField_input PRo r₀ b)
        (oddField_output PRo r₀ b) (v, v₁, v₂)
        (inPort_line PRo (physRoleOf T R) PPt PPt hinj _ (Or.inr (Or.inl ⟨r₀, b, rfl⟩)) _)
        (outPort_field PRo (physRoleOf T R) PPt PPt hinj _ (Or.inr ⟨r₀, b, rfl⟩) _) l o i h) j
  case oddLeaf =>
    intro r₀ b v v₁ v₂ l j
    exact (HKP oddLeaf_hpM) parI upar hparE hp0 r₀ b (Im.oddLeaf r₀ b l (EKP (.oddLeaf r₀ b) (v, v₁, v₂) l)) blkXv
      hptXblk v v₁ v₂ l (lamL (r₀, b) l)
      (fun z r i p q => by
        have h1 := FIn (fun x a' b' => sgn (lamL (r₀, b) l * (upar i p + upar i q)) •
            unitConjF (Im.oddLeaf r₀ b l (EKP (.oddLeaf r₀ b) (v, v₁, v₂) l)) ML (PL x) i p q a' b')
          (fun x => MR (PL x) i p q) 1 1 (.oddLeaf r₀ b) z r l (EKP (.oddLeaf r₀ b) (v, v₁, v₂) l)
            (fun h => hU.oddLeaf r₀ b h _ _ i p q)
        rwa [gaugeFam_line T R F gg] at h1)
      (wIm (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (r₀, b, l, EKP (.oddLeaf r₀ b) (v, v₁, v₂) l))))))))))
      (hD (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (r₀, b, l, EKP (.oddLeaf r₀ b) (v, v₁, v₂) l))))))))))
      (tot (.oddLeaf r₀ b) (v, v₁, v₂) l 0 _ (fun _ => v) _ (fun _ => (l, l)) _ fun o i h =>
        ⟨hnil (oddLeaf_output PRo r₀ b) _ o, ports_line_zero PRo (physRoleOf T R) tagTr lineR
        PΦ (physLetterT T R) PPt PPt PFam H.lines (.oddLeaf r₀ b) (r₀, b) _ (by exact oddLeaf_input PRo r₀ b)
        (oddLeaf_output PRo r₀ b) (v, v₁, v₂)
        (inPort_line PRo (physRoleOf T R) PPt PPt hinj _ (Or.inr (Or.inr ⟨r₀, b, rfl⟩)) _) l o i h⟩) j
  case exch =>
    intro ℓ b v v₁ v₂ l j
    exact (HKP exch_hpM) parI upar hparE hp0 ℓ b (Im.exchL ℓ b l (EKP (.exch ℓ b) (v, v₁, v₂) l))
      (Im.exchR ℓ b l (EKP (.exch ℓ b) (v, v₁, v₂) l)) blkXv hptXblk v v₁ v₂ l (lamL ℓ l)
      (fun z r i p q => by
        have h1 := FCm (fun x a' b' => sgn (lamL ℓ l * (upar i p + upar i q)) •
            unitConjF (Im.exchL ℓ b l (EKP (.exch ℓ b) (v, v₁, v₂) l)) ML (PL x) i p q a' b')
          (fun x => ML (PL x) i p q) 0 1 (.exch ℓ b) z r l (EKP (.exch ℓ b) (v, v₁, v₂) l)
            (fun h => (hU.exch ℓ b h _ _ i p q).1)
        have h2 := FCm (fun x a' b' => sgn (lamL ℓ l * (upar i p + upar i q)) •
            unitConjF (Im.exchR ℓ b l (EKP (.exch ℓ b) (v, v₁, v₂) l)) MR (PL x) i p q a' b')
          (fun x => MR (PL x) i p q) 0 1 (.exch ℓ b) z r l (EKP (.exch ℓ b) (v, v₁, v₂) l)
            (fun h => (hU.exch ℓ b h _ _ i p q).2)
        rw [gaugeFam_line T R F gg] at h1 h2
        exact ⟨h1, h2⟩)
      (wIm (.inr (.inr (.inl (ℓ, b, l, EKP (.exch ℓ b) (v, v₁, v₂) l)))))
      (wIm (.inr (.inr (.inr (.inl (ℓ, b, l, EKP (.exch ℓ b) (v, v₁, v₂) l))))))
      (hD (.inr (.inr (.inl (ℓ, b, l, EKP (.exch ℓ b) (v, v₁, v₂) l)))))
      (hD (.inr (.inr (.inr (.inl (ℓ, b, l, EKP (.exch ℓ b) (v, v₁, v₂) l))))))
      (tot (.exch ℓ b) (v, v₁, v₂) l _ _ _ _ _ _ fun o i h => ports_exch PRo (physRoleOf T R) tagTr lineR PΦ
        (physLetterT T R) PPt PPt PFam H.lines TC (.exch ℓ b) ℓ _ (isSortT_odd PRo b) (exch_input PRo ℓ b)
        (exch_output PRo ℓ b) (v, v₁, v₂) (exch_inPort PRo (physRoleOf T R) PPt PPt hinj ℓ b _)
        (exch_outPort PRo (physRoleOf T R) PPt PPt hinj ℓ b _) l o i h) j
  case counit =>
    intro v l j
    exact counit_hpM PRo (physRoleOf T R) tagTr lineR trXL Pp gg (physLetterT T R) Tf grOf tagged fam mult tagIx enc
      rowI colI blkX multX liveI encA encE encX ιA ptX PFam crd hexM hinjA hinjX H PPt parI v l
      (counit_tot_cut PRo (physRoleOf T R) tagTr lineR Pp gg (physLetterT T R) fam mult tagIx enc rowI colI blkX
        multX liveI encA encE encX ιA ptX ML MR PFam hexM hinjA hinjX hL hR hliveA hptX hptXl hXr hXc PPt hPgl hPgR
        hPgC parI upar blkA hblkA hparA (fun z r a c i p q => FIn (fun x => ML (PL x) i p q)
          (fun x => MR (PL x) i p q) 0 0
          .counit z r a c (fun h => hmCounit h i p q a c)) v l) j
  case reader =>
    intro x v l j
    refine reader_hpM PRo tagTr lineR trXL Pp gg (physLetterT T R) Tf grOf tagged fam mult tagIx enc rowI colI blkX
      multX encA encE encX ιA PFam crd hinjA hinjX H parI x v l (fun t t' ht => ?_) j
    have eF : readerFam PΦ PL (PFam [v]) x 0 = fun b c => listEndFib PΦ b c (rdF x v b c) :=
      funext fun b => funext fun c => phys_reader_fam T R F gR hgR PΦ rdF [v] x 0 b c
    rw [eF] at ht
    have e : x = (PRo).letter ((compiledLetterIdx Lf.period).symm x) :=
      ((compiledLetterIdx Lf.period).apply_symm_apply x).symm
    generalize (compiledLetterIdx Lf.period).symm x = y at e
    subst e
    cases y with
    | even =>
      have hRd : readerKron PΦ PL ((PRo).letter .even) (fun b c => listEndFib PΦ b c (rdF _ v b c)) =
          PPt ((PRo).letter .even) v := by
        have e2 : (fun b c => listEndFib PΦ b c (rdF ((PRo).letter .even) v b c)) =
            fun b c => listEndFib PΦ b c (gaugeRd gg (physLetterT T R) Tf tagIx ((PRo).letter .even) v b c) :=
          funext fun b => funext fun c => by
            rw [hrdA _ v b c (isSortT_even PRo) (fun o => letter_odd_ne_even PRo o)]
        rw [e2]
        exact readerKron_gaugeRd PRo tagTr lineR trXL Pp gg (physLetterT T R) Tf grOf tagged fam mult tagIx ptX H _
          (isSortT_even PRo) (fun o => letter_odd_ne_even PRo o) v
      exact readerP_A PRo Pp gg (physLetterT T R) fam mult tagIx enc rowI colI blkX multX encA encE encX ιA ptX PFam
        parI v ((congrArg (readerKron PΦ PL _) eF).trans hRd) t t' (by rw [eF]; exact ht)
    | odd b =>
      have hX : ActsT PRo ((PRo).letter (.odd b)) := Or.inr ⟨b, rfl⟩
      have hl : ∀ s s', gradingOp (Γc ((PRo).letter (.odd b))) s s' ≠ 0 →
          coordLabels PΦ PL ((PRo).letter (.odd b)) s = coordLabels PΦ PL ((PRo).letter (.odd b)) s' := by
        intro s s' h
        by_cases es : s = s'
        · rw [es]
        · exact absurd (Matrix.diagonal_apply_ne _ es) h
      exact readerP_X PRo Pp gg (physLetterT T R) fam mult enc rowI colI blkX multX liveI encA encE encX ιA hexM hinjA
        hinjX parI upar hparE hp0 b _
        (fun i r => cutRow_comm_readerKron PRo Pp gg (physLetterT T R) fam rowI colI blkX multX liveI ML hexM hinjA
          hinjX hL _ hX _ (fun i r s b' c => hrdXL b v i r s b' c) i r r)
        (fun i r => cutCol_comm_readerKron PRo Pp gg (physLetterT T R) fam rowI colI blkX multX liveI MR hexM hinjA
          hinjX hR _ hX _ (fun i r s b' c => hrdXR b v i r s b' c) i r r)
        (fun s s' h => (readerKron_listEndFib_live T R F Pp gg liveI _ _ (hrdXlive b v) s s' h).1) Γc
        (comm_readerKron_listEndFib PΦ PL _ _ hl _ fun b' c => hrdXΓ b v b' c) (hΓX b) t t' ht
    | line r d =>
      exact readerP_of_even PRo Pp gg (physLetterT T R) fam mult enc rowI colI blkX multX encA encE encX ιA parI _ _
        (fun s j' => parI_cutLine PRo Pp gg (physLetterT T R) fam mult enc rowI colI blkX multX encA encE encX ιA parI
          hp0 (r, d) s j') t t' ht
  case root =>
    intro l j
    exact root_hpM PRo tagTr lineR trXL Pp gg (physLetterT T R) Tf grOf tagged fam mult tagIx enc rowI colI blkX multX
      liveI encA encE encX ιA ML MR PFam crd hexM hinjA hinjX hL hR hliveA H parI upar blkA hblkA hparA
      (fun i p q l' => FOut (fun x => ML (PL x) i p q) (fun x => MR (PL x) i p q) 0 0 .root [] refs₀ l' l'
        (fun h => hmRoot h i p q l' l')) l j
  case swap =>
    intro ℓ ℓ' l j
    exact swap_hpM PRo tagTr lineR trXL Pp gg (physLetterT T R) Tf grOf tagged fam mult tagIx enc rowI colI blkX multX
      encA encE encX ιA crd hinjA hinjX H parI hp0 ℓ ℓ' _ j
  case block =>
    have hcomm : ∀ (z : List (Fin D)) (bw : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀),
        FamComm PRo PΦ PL (ptAt PΦ PL PPt z) (PFam z) (.block bw) := fun z w => by
      have h := phys_blk_f T R F PΦ C O RGℓ hRGℓ e gR hgR rdF hO hzero hBlk z.get w
      rw [List.ofFn_get] at h
      refine famComm_block_congr_even PRo PΦ PL _ _ (fun t => ?_) _ w h
      rw [hPgj z.get t, List.ofFn_get]
    intro w l j
    refine block_parM crd parI _ _ _ _ (fun g o i h => ?_) j
    rw [block_offset (ρ := PRo) w]
    exact tagBlockU_ioM PRo (physRoleOf T R) tagTr lineR trXL Pp gg (physLetterT T R) Tf grOf tagged fam mult tagIx
      enc rowI colI blkX multX liveI encA encE encX ιA ptX crd hexM hinjA hinjX hliveA H hptX ML MR PFam hL hR hptXl
      hXr hXc PPt hPgl hPgR hPgC hinj (physFam_coupon_free T R F PΦ gR hgR rdF) hcomm (fun _ => rfl) w
      (fun z r a c i p q => FCm (fun x => ML (PL x) i p q) (fun x => ML (PL x) i p q) _ 0 (.block w)
        z r a c (fun h => (hU.block w h a c i p q).1))
      (fun z r a c i p q => FCm (fun x => MR (PL x) i p q) (fun x => MR (PL x) i p q) _ 0 (.block w)
        z r a c (fun h => (hU.block w h a c i p q).2)) l g o i h

end PhysKeySums

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
