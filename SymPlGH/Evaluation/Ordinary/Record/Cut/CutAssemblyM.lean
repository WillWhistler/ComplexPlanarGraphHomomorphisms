module

public import SymPlGH.Evaluation.Ordinary.Record.PhysMatrixUnitConds
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CfgBlkTags
public import SymPlGH.Evaluation.Ordinary.Record.PhysAvgConds
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LoopGauge
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation
public import SymPlGH.Evaluation.Ordinary.Record.Notation

/-!
# The typed record evaluation of the physical record tables at the cut with matrix indices

Let the fibre of the record be a plain palette in a gauge whose units at the cut are the indicators of the moves of
the matrix indices of the live coordinates, every coordinate of `A` live and the read projection of a typed `X` the
indicator of its live coordinates in the gauge (`hPXlive`), with the frames at the cut with matrix indices
(`cutFrM`). Let the readers be the controlled projectors `RQ`, and the controls of the supports, at the readers and at
the grades, the support controls `RQℓ`, the controlled projectors divided by their scales (Theorem 17.23: the
reciprocal factor is kept if a different normalization is used). The conditions of the role, reader
and plain atoms at the
configured data (`physRoleCondsL_gaugeM`, `physReaderCondsL_gaugeM`, `physPlainCondsL_gaugeM`) then hold from facts of
the record in the coordinates of the palette: the components of both on the sort letters other than a typed `X` are the
tags (`hRQA`, `h_rq_al`), those of a typed `X` vanish off the step of the label by the tag (`hRQX`, `h_rq_xl`) and commute
with the units of the letter (`hQL`, `hQR`, `hQLl`, `hQRl`), the support controls absorb the controlled projectors
(`hAbsQ`) and on a typed `X` are absorbed by its read projection (`hQPXl`), so that in the gauge both vanish off the
live coordinates (`live_of_absorb`, `conj_absorb`); the coupon maps carry the units of their letters (`hU`). The loop
average at a label passes to the gauge (`rval_gauge`), the supports of the frames are dual under the reversal of the
strands (`cutM_hspDual`) and the pure cups have their form (`cutM_pureCupForm`). With the grade laws (`hGL`, `hroot`),
the field elements of the coefficients (`hCI`), the value identity (`h4C`) and algebraic entries with the identities of
the fibre tables, the physical record tables have a typed record evaluation with its entries at the face labels
(`nonempty_faceEntries_cutM`,
from `nonempty_faceEntries_phys_avg_cfg`).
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

section CutAssemblyM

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

open scoped SymPlGH.Evaluation.Ordinary.TypedRecord.Notation.MFr_MTup

/-- **A matrix absorbed on both sides by the indicator of a set of coordinates has its nonzero entries there.** -/
theorem live_of_absorb {m : Type} [Fintype m] [DecidableEq m] (f : m → Bool) (A : Matrix m m ℂ)
    (h1 : Matrix.diagonal (fun i => if f i = true then (1 : ℂ) else 0) * A = A)
    (h2 : A * Matrix.diagonal (fun i => if f i = true then (1 : ℂ) else 0) = A) (i j : m) (hA : A i j ≠ 0) :
    f i = true ∧ f j = true := by
  refine ⟨by_contra fun hf => hA ?_, by_contra fun hf => hA ?_⟩
  · have e := congrFun (congrFun h1 i) j
    simp only [Matrix.diagonal_mul] at e
    rw [← e, ite_eq_right hf, zero_mul]
  · have e := congrFun (congrFun h2 i) j
    simp only [Matrix.mul_diagonal] at e
    rw [← e, ite_eq_right hf, mul_zero]

/-- **A matrix absorbed on both sides by a projection has its conjugate by an isometry absorbed by the conjugate of
the projection.** -/
theorem conj_absorb {m : Type} [Fintype m] [DecidableEq m] (U Pm A : Matrix m m ℂ) (hU : Uᴴ * U = 1)
    (h1 : Pm * A = A) (h2 : A * Pm = A) :
    U * Pm * Uᴴ * (U * A * Uᴴ) = U * A * Uᴴ ∧ U * A * Uᴴ * (U * Pm * Uᴴ) = U * A * Uᴴ := by
  constructor
  · calc U * Pm * Uᴴ * (U * A * Uᴴ) = U * (Pm * (Uᴴ * U) * A) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * A * Uᴴ := by rw [hU, Matrix.mul_one, h1]
  · calc U * A * Uᴴ * (U * Pm * Uᴴ) = U * (A * (Uᴴ * U) * Pm) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * A * Uᴴ := by rw [hU, Matrix.mul_one, h2]

/-- **The loop average at a label passes to a gauge**: the readings at the gauged opened points are the readings at the
opened points (`rval_gauge`). -/
theorem loopAverage_gauge {x₀ : J₀} (hL₀ : LoopAverage C₀ x₀) : LoopAverage (CodeFibre.gauge Pp gg C₀) x₀ :=
  fun m N hN => by
    obtain ⟨N', hN', h⟩ := hL₀ m N hN
    exact ⟨N', hN', fun w => by simp only [rval_gauge]; exact h w⟩

include hexM hinjA hinjX hL hR hzero in
/-- **The typed record evaluation of the physical record tables at the cut with matrix indices** (`nonempty_faceEntries_phys_avg_cfg` with the conditions `physRoleCondsL_gaugeM`, `physReaderCondsL_gaugeM`,
`physPlainCondsL_gaugeM`): the readers and the grade controlled projectors are the controlled projectors `RQℓ`; the
facts of the record are stated in the coordinates of the palette; every coordinate of `A` is live (`hliveA`) and the
read projection `PXf` of a typed `X`, which absorbs its support controls (`hQPXl`), is in the gauge the indicator of
its live coordinates (`hPXlive`); the support controls of a typed `X` lie under the block units of the centre choices of
its tags (`h_rq_xblkl`). -/
theorem nonempty_faceEntries_cutM [Fintype Blk] (x₀ : J₀) (hO : OpsLiteral C₀ O)
    (finite : ∀ X Y : Word (PLetter Lf.period),
      (projectiveRay ℂ '' Set.range (F.read' : Diagram F.Gen X Y → _)).Finite)
    (hL₀ : LoopAverage C₀ x₀)
    -- the frames at the cut with matrix indices and their cups
    (hιA : ∀ v : Gy (PL ((PRo).letter .even)), ιA _ (ιA _ v) = v)
    (hιg : ∀ v : Gy (PL ((PRo).letter .even)), grOf _ (ιA _ v) = (grOf _ v)⁻¹)
    (hAdual : ∀ (m l : J₀) (i : Rg.Idx (.letter (PL ((PRo).letter .even))) m l),
      ∃ i' : Rg.Idx (.letter (PL ((PRo).letter .even))) l m, fam _ l m i' = ιA _ (fam _ m l i) ∧
        rowI _ l m i' = colI _ m l i ∧ colI _ l m i' = rowI _ m l i)
    (hXdual : ∀ (b : Bool) (m l : J₀) (i : Rg.Idx (.letter (PL ((PRo).letter (.odd b)))) m l),
      ∃ i' : Rg.Idx (.letter (PL ((PRo).letter (.odd (!b))))) l m, blkX _ l m i' = (blkX _ m l i).swap ∧
        rowI _ l m i' = colI _ m l i ∧ colI _ l m i' = rowI _ m l i ∧ multX _ l m i' = multX _ m l i)
    (hXtr : ∀ (b : Bool) (m l : J₀), trXL (!b) l m = (trXL b m l)⁻¹)
    (hLdual : ∀ (r : Fin Lf.period) (b : Bool) (m : J₀), lineR (-r, !b) (lineR (r, b) m) = m)
    (LB : LetterBends (physRoles T R) F (physLetterT T R))
    (hcupM : ∀ (x : CompiledLetter Lf.period) (l m : J₀)
      (s' : Fin (pdim PΦ PL ((PRo).letter (CompiledLetter.dualL x)))) (t : Fin (pdim PΦ PL ((PRo).letter x))),
      coordLabels PΦ PL _ s' = (l, m) → coordLabels PΦ PL _ t = (m, l) →
      (kronAt PΦ PL [(PRo).letter (CompiledLetter.dualL x), (PRo).letter x] l l *
          cupFamily PRo PΦ (physLetterT T R) LB x l l * (kronAt PΦ PL [] l l)ᴴ) (s', (t, ())) () =
        if grT PΦ PL (MFr).gr _ s' = (grT PΦ PL (MFr).gr _ t)⁻¹ ∧
            tupT PΦ PL (sOf PRo) MTup _ s' = tupT PΦ PL (sOf PRo) MTup _ t ∘ cupRevIdx PRo (sOf PRo) (sOf_dualL PRo) x
        then 1 else 0)
    -- the controlled projectors
    (hRQA : ∀ (x : Fin (physTables T R).letters) (v : Fin D) (b c : J₀), IsSortT PRo x →
      (∀ o, (PRo).letter (.odd o) ≠ x) → codeCompOf C₀ ⟨RQ x, (h_rq x).mem⟩ b c (e v) = Tf (PL x) (tagIx x v) b c)
    (h_rq_al : ∀ (x : Fin (physTables T R).letters) (v : Fin D) (b c : J₀), IsSortT PRo x →
      (∀ o, (PRo).letter (.odd o) ≠ x) → codeCompOf C₀ ⟨RQℓ x, (hRQℓ x).mem⟩ b c (e v) = Tf (PL x) (tagIx x v) b c)
    (hRQX : ∀ (o : Bool) (v : Fin D) (b c : J₀), c ≠ tagTr v • b →
      codeCompOf C₀ ⟨RQ ((PRo).letter (.odd o)), (h_rq _).mem⟩ b c (e v) = 0)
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
    -- the centre choices of the opened points on a typed `X`, a pair of blocks, under whose units the support
    -- controls lie; the units of a typed `X` multiply as matrix units
    (blkXv : Bool → Fin D → Blk × Blk)
    (h_rq_xblkl : ∀ (o : Bool) (v : Fin D) (b c : J₀),
      codeCompOf C₀ ⟨RQℓ ((PRo).letter (.odd o)), (hRQℓ _).mem⟩ b c (e v) =
        (∑ p, ML (PL ((PRo).letter (.odd o))) (blkXv o v).1 p p b c) *
          (∑ q, MR (PL ((PRo).letter (.odd o))) (blkXv o v).2 q q b c) *
            codeCompOf C₀ ⟨RQℓ ((PRo).letter (.odd o)), (hRQℓ _).mem⟩ b c (e v))
    (hRQXblk : ∀ (o : Bool) (v : Fin D) (b c : J₀),
      codeCompOf C₀ ⟨RQ ((PRo).letter (.odd o)), (h_rq _).mem⟩ b c (e v) =
        (∑ p, ML (PL ((PRo).letter (.odd o))) (blkXv o v).1 p p b c) *
          (∑ q, MR (PL ((PRo).letter (.odd o))) (blkXv o v).2 q q b c) *
            codeCompOf C₀ ⟨RQ ((PRo).letter (.odd o)), (h_rq _).mem⟩ b c (e v))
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
    (htrXL : ∀ o (l : J₀) v, trXv tagTr trXL o l v • l = tagTr v • l)
    (htagIx : Function.Injective (tagIx ((PRo).letter .even)))
    -- the coupon maps, the collected blocks, the grade laws and the coefficients
    (Im : GateImpls Blk B Lf.period J₀) (upar : Blk → Fin B → ZMod 2)
    (parP : ∀ y (a b : J₀), Rg.Idx (.letter y) a b → ZMod 2) (lamL : LineLetter Lf.period → J₀ → ZMod 2)
    (hU : CouponUnitLaws T R F Pp gR hgR ML MR Im upar parP lamL) (wIm : GateKey Lf.period J₀ → Blk → ZMod 2)
    (hIm : ∀ k i r p, upar ((Im.at k).blk i) r ≠ upar i p + wIm k i →
      (Im.at k).W i r p = 0 ∧ (Im.at k).Wi i p r = 0)
    -- the parities: of the coordinates in the gauge, of the index slots and of the strands, and the frame shifts
    (Γc : ∀ x : Fin (physTables T R).letters, Fin (pdim PΦ PL x) → ZMod 2)
    (hgΓ : ∀ x a b, gg.U (.letter (PL x)) a b * gradingOp (parP (PL x) a b) * (gg.U (.letter (PL x)) a b)ᴴ =
      colBlocks PΦ PL (fun x => gradingOp (Γc x)) x a b)
    (hΓt : ∀ x v, gradingOp (Γc x) * PPt x v = PPt x v * gradingOp (Γc x))
    (frSh : Slot Lf.period (physTables T R).letters (physTables T R).signature.coupons → Config D → J₀ → ZMod 2)
    (parI : Fin n → ZMod 2) (parS : Fin sd → ZMod 2) (hpar : ∀ g j, parS (crd (g, j)) = parI j)
    (hpE : ∀ l j r, parI (encE (l, j, r)) = upar j r) (blkA : Gy (PL ((PRo).letter .even)) → Blk)
    (hblkA : ∀ t, (coreT Pp gg (physLetterT T R) fam blkX multX ((PRo).letter .even) t).2.2.1 =
      (blkA (coreT Pp gg (physLetterT T R) fam blkX multX _ t).2.1,
        blkA (ιA _ (coreT Pp gg (physLetterT T R) fam blkX multX _ t).2.1)))
    (hpA : ∀ l g r, parI (encA ((PRo).letter .even) (l, g, r)) = upar (blkA g) r)
    (hp0 : parI 0 = 0)
    (hpU : ∀ b t, parI (tupT PΦ PL (sOf PRo) MTup ((PRo).letter (.odd b)) t
      ⟨if b then 1 else 2, by have := sOf_odd PRo b; split <;> omega⟩) = 0)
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
    (hfrL : ∀ sl v v₁ v₂ l, HomogMat parI (keyFrL R.L.complexEmbedding crd parS PK MFr MTup sl v v₁ v₂ l)
      (frSh sl (v, v₁, v₂) l))
    (hfrRL : ∀ sl (τ : Config D) h l,
      HomogMat parI (keyFrRL tagTr (trXv tagTr trXL) R.L.complexEmbedding crd PK MFr MTup sl τ.1 h l) (frSh sl τ l))
    (hplainL : ∀ sl (τ : Config D) l, sl.Plain →
      HomogMat parS (keyPlainML R.L.complexEmbedding crd parS PK MFr MTup sl l) (frSh sl τ l))
    (hBlk : ∀ bw : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀,
      PhysLegLaw T R F O RQℓ gR ((PRo).coupon (.block bw)) 0 ((PRo).words bw).length)
    (hGL : GuardLaws PRo (physRoleOf T R) tagTr lineR PPt PPt PFam)
    (hroot : ∀ (l : J₀) o i, rootBlk PRo PFam l o i ≠ 0 → ∀ c ∈ tupStrands crd MFr MTup o, ∃ j, c = crd (1, j))
    (hCI : CoefInclusion PRo (physRoleOf T R) PΦ PL R.L.complexEmbedding PPt PPt PFam)
    -- the value identity and algebraic entries with the identities of the fibre tables
    (h4C : ∀ G, R.L.complexEmbedding (physScalar T R G) *
        Expr.value (pdim PΦ PL)
          (recMat PΦ (physLetterT T R)
            (couponGen (physLetterT T R) (fun c => RoleParity (physRoleOf T R c)) gR fun c h => (hgR c h).mem)
            (rootScale J₀ PRo))
          (compiledExprOf PRo Lf.toPeriodicLift.period_pos physCollect (physCode G)) () () =
      R.L.complexEmbedding (R.ι (value P G.val.val)))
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
    Nonempty (FaceEntries P) ∧
      SymPlGH.Paper.Section17Scheme.RecordsMeans PC e (pdim PΦ PL)
        (recMat PΦ (physLetterT T R)
          (couponGen (physLetterT T R) (fun c => RoleParity (physRoleOf T R c)) gR fun c h => (hgR c h).mem)
          (rootScale J₀ PRo)) (recTag PΦ (physLetterT T R) RdF)
        (fun G => compiledExprOf PRo Lf.toPeriodicLift.period_pos physCollect (physCode G)) := by
  have hcomp : ∀ (x : Fin (physTables T R).letters) (v : Fin D) (b c : J₀),
      codeCompOf PC ⟨RQ x, (h_rq x).mem⟩ b c (e v) = RdF x v b c := fun _ _ _ _ => rfl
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
  have hrdXblk : ∀ (o : Bool) (v : Fin D) (b c : J₀) (i j : Rg.Idx (.letter (PL ((PRo).letter (.odd o)))) b c),
      RdF ((PRo).letter (.odd o)) v b c i j ≠ 0 → blkX _ b c i = blkXv o v ∧ blkX _ b c j = blkXv o v :=
    fun o v b c i j h => by
      have hQ := codeComp_absorb_of_blk (fun i p q => ML (PL ((PRo).letter (.odd o))) i p q b c)
        (fun i p q => MR (PL ((PRo).letter (.odd o))) i p q b c) _ (blkXv o v) (hmulL o b c) (hmulR o b c)
        (hcommLR o b c) (hRQXblk o v b c) (fun i p q => hQL o v i p q b c) (fun i p q => hQR o v i p q b c)
      change codeCompOf PC ⟨RQ ((PRo).letter (.odd o)), (h_rq _).mem⟩ b c (e v) i j ≠ 0 at h
      rw [codeCompOf_gauge] at h
      obtain ⟨⟨-, h1⟩, ⟨-, h2⟩⟩ := gauge_absorb_blk (hL := hL) (hR := hR) (o := o) (β := blkXv o v) (hQ1 := hQ.1)
        (hQ2 := hQ.2.1) (hQ3 := hQ.2.2.1) (hQ4 := hQ.2.2.2) (h := h)
      exact ⟨h1, h2⟩
  have hrdXlive : ∀ (o : Bool) (v : Fin D) (b c : J₀) (i j : Rg.Idx (.letter (PL ((PRo).letter (.odd o)))) b c),
      codeCompOf PC ⟨RQ ((PRo).letter (.odd o)), (h_rq _).mem⟩ b c (e v) i j ≠ 0 →
        liveI _ b c i = true ∧ liveI _ b c j = true := fun o v b c i j h =>
    live_of_absorb _ _ (hGQ o v b c).1 (hGQ o v b c).2 i j h
  have hrdA : ∀ (x : Fin (physTables T R).letters) (v : Fin D) (b c : J₀), IsSortT PRo x →
      (∀ o, (PRo).letter (.odd o) ≠ x) → RdF x v b c = gaugeRd gg (physLetterT T R) Tf tagIx x v b c :=
    fun x v b c hx hX => physRdF_gauge T R F Pp gg C₀ RQ h_rq e Tf tagIx hRQA x v b c hx hX
  have hrdX : ∀ (o : Bool) (v : Fin D) (l c : J₀), c ≠ tagTr v • l → RdF ((PRo).letter (.odd o)) v l c = 0 :=
    fun o v l c hc => physRdF_odd T R F Pp gg C₀ RQ h_rq e tagTr hRQX o v l c hc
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
  have hAbs : ∀ (x : Fin (physTables T R).letters) (v : Fin D) (b c : J₀), IsSortT PRo x →
      codeCompOf PC ⟨RQℓ x, (hRQℓ x).mem⟩ b c (e v) * RdF x v b c = RdF x v b c ∧
        RdF x v b c * codeCompOf PC ⟨RQℓ x, (hRQℓ x).mem⟩ b c (e v) = RdF x v b c := fun x v b c hx => by
    show codeCompOf PC ⟨RQℓ x, (hRQℓ x).mem⟩ b c (e v) * codeCompOf PC ⟨RQ x, (h_rq x).mem⟩ b c (e v) =
        codeCompOf PC ⟨RQ x, (h_rq x).mem⟩ b c (e v) ∧
      codeCompOf PC ⟨RQ x, (h_rq x).mem⟩ b c (e v) * codeCompOf PC ⟨RQℓ x, (hRQℓ x).mem⟩ b c (e v) =
        codeCompOf PC ⟨RQ x, (h_rq x).mem⟩ b c (e v)
    rw [codeCompOf_gauge, codeCompOf_gauge]
    have hU := (gg.U_unitary (.letter (PL x)) b c).1
    constructor
    · calc gg.U _ b c * codeCompOf C₀ ⟨RQℓ x, (hRQℓ x).mem⟩ b c (e v) * (gg.U _ b c)ᴴ *
            (gg.U _ b c * codeCompOf C₀ ⟨RQ x, (h_rq x).mem⟩ b c (e v) * (gg.U _ b c)ᴴ) =
          gg.U _ b c * (codeCompOf C₀ ⟨RQℓ x, (hRQℓ x).mem⟩ b c (e v) * ((gg.U _ b c)ᴴ * gg.U _ b c) *
            codeCompOf C₀ ⟨RQ x, (h_rq x).mem⟩ b c (e v)) * (gg.U _ b c)ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hU, Matrix.mul_one, (hAbsQ x v b c hx).1]
    · calc gg.U _ b c * codeCompOf C₀ ⟨RQ x, (h_rq x).mem⟩ b c (e v) * (gg.U _ b c)ᴴ *
            (gg.U _ b c * codeCompOf C₀ ⟨RQℓ x, (hRQℓ x).mem⟩ b c (e v) * (gg.U _ b c)ᴴ) =
          gg.U _ b c * (codeCompOf C₀ ⟨RQ x, (h_rq x).mem⟩ b c (e v) * ((gg.U _ b c)ᴴ * gg.U _ b c) *
            codeCompOf C₀ ⟨RQℓ x, (hRQℓ x).mem⟩ b c (e v)) * (gg.U _ b c)ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hU, Matrix.mul_one, (hAbsQ x v b c hx).2]
  exact nonempty_faceEntries_phys_avg_cfg T R D tagTr lineR trXL (Fintype.equivFin J₀) x₀ crd
    (keyFrL R.L.complexEmbedding crd parS PK MFr MTup)
    (keyFrRL tagTr (trXv tagTr trXL) R.L.complexEmbedding crd PK MFr MTup) frSh parI parS hpar hfrL hfrRL
    (keyPlainML R.L.complexEmbedding crd parS PK MFr MTup) hplainL
    F PΦ PC O hO.gauge finite hzero (loopAverage_gauge F Pp gg C₀ hL₀) e MFr
    (cutM_hspDual PRo tagTr lineR trXL Pp gg (physLetterT T R) Tf grOf tagged fam mult tagIx enc rowI colI blkX multX
      encA encE encX ιA H hinjA hinjX hιA hιg hAdual hXdual hXtr hLdual)
    LB
    (cutM_pureCupForm PRo tagTr lineR trXL Pp gg (physLetterT T R) Tf grOf tagged fam mult tagIx enc rowI colI blkX
      multX encA encE encX ιA H hinjA hinjX LB (Pr := R.L.toMatrixValuePresentation D) R.L.complexEmbedding crd hcupM)
    (keyCL crd PK) gR hgR RdF RQ h_rq hcomp RQℓ hRQℓ hAbs RQℓ hRQℓ hAbs hBlk
    (fun G => physRoleCondsL_gaugeM T R F Pp gg PC O RQℓ hRQℓ RQℓ hRQℓ gR hgR hzero RdF RQ h_rq e tagTr lineR trXL
      Tf grOf tagged fam mult tagIx enc PtX H crd rowI colI blkX multX liveI encA encE encX ιA ML MR hexM hinjA hinjX
      hL hR (fun _ => hliveA _ _ _) hptXlive hO.gauge hcomp hPj hPgj hptX hptXl hXr hXc blkXv hptXblk Im upar parP
      lamL hU wIm hIm Γc hgΓ hΓt frSh parI parS hpar hpE blkA hblkA hpA hp0 hpU hΓX hGL hroot hCI G)
    (fun G => physReaderCondsL_gaugeM T R F Pp gg PC O RQℓ hRQℓ RQℓ hRQℓ gR hgR hzero RdF RQ h_rq e tagTr lineR
      trXL Tf grOf tagged fam mult tagIx enc PtX H crd rowI colI blkX multX liveI encA encE encX ιA ML MR hexM hinjA
      hinjX hL hR (fun _ => hliveA _ _ _) hO.gauge hcomp hPj hPgj hrdA hrdX hrdXL hrdXR hrdXlive blkXv hrdXblk htrXL
        hptX hptXl hXc
      hCI frSh parS G)
    (fun G => physPlainCondsL_gaugeM T R F Pp gg PC O RQℓ hRQℓ RQℓ hRQℓ gR hgR hzero RdF RQ h_rq e tagTr lineR trXL
      Tf grOf tagged fam mult tagIx enc PtX H crd rowI colI blkX multX liveI encA encE encX ιA ML MR hexM hinjA hinjX
      hL hR (fun _ => hliveA _ _ _) hO.gauge hcomp hPj hPgj hptX hptXl hXr hXc hrdA hBlk Im upar parP lamL hU hιA
      htagIx hCI frSh parS G)
    h4C w hf hw htrans10 htrans4

end CutAssemblyM

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
