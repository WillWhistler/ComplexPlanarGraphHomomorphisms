module

public import SymPlGH.Evaluation.Ordinary.Record.PhysGaugeConds
public import SymPlGH.Evaluation.Ordinary.Record.PhysGaugeTags
public import SymPlGH.Evaluation.Ordinary.Record.PhysMatrixUnits
public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitCutRoles
public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitBlockKeys
public import SymPlGH.Evaluation.Ordinary.Record.Strands.EdgeKeyedImpl
public import SymPlGH.Evaluation.Ordinary.Record.Strands.EdgeKeyedPar
public import SymPlGH.Evaluation.Ordinary.Record.Strands.GateImpls
public import SymPlGH.Evaluation.Ordinary.Record.Strands.GateImplsKeys
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation
public import SymPlGH.Evaluation.Ordinary.Record.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The conditions of the role and reader atoms of the physical record tables at the cut with matrix indices

See Lemma 17.27.

Let the fibre of the record be the fibre of palette data in a gauge whose units at the cut are the
indicators of the moves of the matrix indices of the live coordinates (`hexM`, `hinjA`, `hinjX`, `hL`, `hR`), every
coordinate of `A` live (`hliveA`) and the projectors of a typed `X` supported on live coordinates (`hptXlive`), with the
frames at the cut with matrix indices (`cutFrM`). When the coupon maps of the guarded roles carry the units of their
letters as their routing prescribes, the edges, the line exchanges, the fields and the odd leaves through the
implementers of their gates (`CouponUnitLaws`), the fibre families of their coupons do so in the gauge
(`physFam_comm_gauge`, …), so the blocks of the guarded roles are keyed at their carriers, those through implementers
at sets of keys with rank one besides the carriers (`edge_hkW`, …) when the projectors of the tags of a typed `X` lie on
one pair of blocks (`hptXblk`), and with the reader projectors the projectors of the tags (`hPj`, `hPgj`) the conditions
of the role atoms hold (`physRoleCondsL_gaugeM`).
When the families of the readers of a typed `X` commute with the units of the letter in the gauge (`hrdXL`, `hrdXR`)
and vanish off its live coordinates (`hrdXlive`, `readerKron_listEndFib_live`), the units of the slots commute with
their Kronecker operators, and the conditions of the reader atoms hold (`physReaderCondsL_gaugeM`). The projector of a
typed `X` taken from its controlled projector (`physPtX`) keeps the labels (`physPtX_labels`) and commutes with the
units of the slots when the components of the controlled projector commute with the units of the letter
(`physPtX_cutRow_comm`, `physPtX_cutCol_comm`).
-/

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

section PhysCondsM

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

/-- **The laws of the units of the letters at the coupon maps of the guarded roles** (Section 17): at a coupon of
correct parity the map commutes with the units of its letters at the positions its routing joins, or the units act
alike on it or after it. The copy carries the right units of its input to those of its
second output and the right units of its first output to the left units of its second; a split and a cup carry the left
units of their input to those of their first output, the right units of their input to those of their second output and
the right units of their first output to the left units of their second; a cap identifies, after it, the right units of
its first input with the left units of its second and the left units of its first input with the right units of its
second; an edge carries the left units of its input to the right units of its output and the right units to the left
units, with the indices exchanged; a field and a line exchange carry the units of their output to those of the letter
after the line in their input; an odd leaf identifies, after it, the left and the right units of the letter after its
line; a collected block carries the left and the right units of its input to those of its output `A`. The edge, the
line exchanges, the fields and the odd leaves carry the units through the implementers of their
gates (`Im`; Lemma 17.27). With matrix units of parities `upar` at every block Lemma 17.20 the edge carries them with
the sign of the supertranspose and the parity operator `parP` of its output to the power of the parity of the unit,
and commutes with the parity operators; at a line endpoint or exchange the units of the letter crossing the line carry
the sign of the parity `lamL` of the line times the parity of the unit. -/
structure CouponUnitLaws (Im : GateImpls Blk B Lf.period J₀) (upar : Blk → Fin B → ZMod 2)
    (parP : ∀ y (a b : J₀), Rg.Idx (.letter y) a b → ZMod 2) (lamL : LineLetter Lf.period → J₀ → ZMod 2) : Prop where
  copy : ∀ (h : RoleParity (physRoleOf T R ((PRo).coupon .copy))) (a c : J₀) (i : Blk) (p q : Fin B),
    shapeAt Pp.fibre PL (fun x => MR (PL x) i p q) ((PSig).output ((PRo).coupon .copy)) 1 a c *
        Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c =
      Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c *
        shapeAt Pp.fibre PL (fun x => MR (PL x) i p q) ((PSig).input ((PRo).coupon .copy)) 0 a c ∧
    shapeAt Pp.fibre PL (fun x => MR (PL x) i p q) ((PSig).output ((PRo).coupon .copy)) 0 a c *
        Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c =
      shapeAt Pp.fibre PL (fun x => ML (PL x) i p q) ((PSig).output ((PRo).coupon .copy)) 1 a c *
        Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c
  split : ∀ (b : Bool) (h : RoleParity (physRoleOf T R ((PRo).coupon (.split b)))) (a c : J₀) (i : Blk)
    (p q : Fin B),
    shapeAt Pp.fibre PL (fun x => ML (PL x) i p q) ((PSig).output ((PRo).coupon (.split b))) 0 a c *
        Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c =
      Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c *
        shapeAt Pp.fibre PL (fun x => ML (PL x) i p q) ((PSig).input ((PRo).coupon (.split b))) 0 a c ∧
    shapeAt Pp.fibre PL (fun x => MR (PL x) i p q) ((PSig).output ((PRo).coupon (.split b))) 1 a c *
        Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c =
      Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c *
        shapeAt Pp.fibre PL (fun x => MR (PL x) i p q) ((PSig).input ((PRo).coupon (.split b))) 0 a c ∧
    shapeAt Pp.fibre PL (fun x => MR (PL x) i p q) ((PSig).output ((PRo).coupon (.split b))) 0 a c *
        Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c =
      shapeAt Pp.fibre PL (fun x => ML (PL x) i p q) ((PSig).output ((PRo).coupon (.split b))) 1 a c *
        Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c
  cup : ∀ (b : Bool) (h : RoleParity (physRoleOf T R ((PRo).coupon (.cup b)))) (a c : J₀) (i : Blk) (p q : Fin B),
    shapeAt Pp.fibre PL (fun x => ML (PL x) i p q) ((PSig).output ((PRo).coupon (.cup b))) 0 a c *
        Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c =
      Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c *
        shapeAt Pp.fibre PL (fun x => ML (PL x) i p q) ((PSig).input ((PRo).coupon (.cup b))) 0 a c ∧
    shapeAt Pp.fibre PL (fun x => MR (PL x) i p q) ((PSig).output ((PRo).coupon (.cup b))) 1 a c *
        Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c =
      Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c *
        shapeAt Pp.fibre PL (fun x => MR (PL x) i p q) ((PSig).input ((PRo).coupon (.cup b))) 0 a c ∧
    shapeAt Pp.fibre PL (fun x => MR (PL x) i p q) ((PSig).output ((PRo).coupon (.cup b))) 0 a c *
        Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c =
      shapeAt Pp.fibre PL (fun x => ML (PL x) i p q) ((PSig).output ((PRo).coupon (.cup b))) 1 a c *
        Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c
  cap : ∀ (b : Bool) (h : RoleParity (physRoleOf T R ((PRo).coupon (.cap b)))) (a c : J₀) (i : Blk) (p q : Fin B),
    Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c *
        shapeAt Pp.fibre PL (fun x => MR (PL x) i p q) ((PSig).input ((PRo).coupon (.cap b))) 0 a c =
      Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c *
        shapeAt Pp.fibre PL (fun x => ML (PL x) i p q) ((PSig).input ((PRo).coupon (.cap b))) 1 a c ∧
    Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c *
        shapeAt Pp.fibre PL (fun x => ML (PL x) i p q) ((PSig).input ((PRo).coupon (.cap b))) 0 a c =
      Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c *
        shapeAt Pp.fibre PL (fun x => MR (PL x) i p q) ((PSig).input ((PRo).coupon (.cap b))) 1 a c
  edge : ∀ (b : Bool) (h : RoleParity (physRoleOf T R ((PRo).coupon (.edge b)))) (a c : J₀) (i : Blk) (p q : Fin B),
    shapeAt Pp.fibre PL (fun x a' b' => sgn (upar i p * (upar i p + upar i q)) •
          (unitConjF (Im.edgeΨ b a c) ML (PL x) i p q a' b' *
            gradingOp fun s => (upar i p + upar i q) * parP (PL x) a' b' s))
        ((PSig).output ((PRo).coupon (.edge b))) 0 a c *
        Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c =
      Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c *
        shapeAt Pp.fibre PL (fun x => MR (PL x) i q p) ((PSig).input ((PRo).coupon (.edge b))) 0 a c ∧
    shapeAt Pp.fibre PL (fun x a' b' => sgn (upar i p * (upar i p + upar i q)) •
          (unitConjF (Im.edgeΦ b a c) MR (PL x) i p q a' b' *
            gradingOp fun s => (upar i p + upar i q) * parP (PL x) a' b' s))
        ((PSig).output ((PRo).coupon (.edge b))) 0 a c *
        Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c =
      Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c *
        shapeAt Pp.fibre PL (fun x => ML (PL x) i q p) ((PSig).input ((PRo).coupon (.edge b))) 0 a c
  edgeEven : ∀ (b : Bool) (h : RoleParity (physRoleOf T R ((PRo).coupon (.edge b)))) (a c : J₀),
    shapeAt Pp.fibre PL (fun x a' b' => gradingOp (parP (PL x) a' b')) ((PSig).output ((PRo).coupon (.edge b))) 0 a c *
        Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c =
      Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c *
        shapeAt Pp.fibre PL (fun x a' b' => gradingOp (parP (PL x) a' b')) ((PSig).input ((PRo).coupon (.edge b))) 0 a c
  evenField : ∀ (r : Fin Lf.period) (h : RoleParity (physRoleOf T R ((PRo).coupon (.evenField r)))) (a c : J₀)
    (i : Blk) (p q : Fin B),
    shapeAt Pp.fibre PL (fun x a' b' => sgn (lamL (r, false) a * (upar i p + upar i q)) •
          unitConjF (Im.evenFieldL r a c) ML (PL x) i p q a' b')
        ((PSig).output ((PRo).coupon (.evenField r))) 0 a c *
        Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c =
      Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c *
        shapeAt Pp.fibre PL (fun x => ML (PL x) i p q) ((PSig).input ((PRo).coupon (.evenField r))) 1 a c ∧
    shapeAt Pp.fibre PL (fun x => unitConjF (Im.evenFieldR r a c) MR (PL x) i p q)
        ((PSig).output ((PRo).coupon (.evenField r))) 0 a c *
        Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c =
      Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c *
        shapeAt Pp.fibre PL (fun x => MR (PL x) i p q) ((PSig).input ((PRo).coupon (.evenField r))) 1 a c
  oddField : ∀ (r : Fin Lf.period) (b : Bool) (h : RoleParity (physRoleOf T R ((PRo).coupon (.oddField r b))))
    (a c : J₀) (i : Blk) (p q : Fin B),
    shapeAt Pp.fibre PL (fun x a' b' => sgn (lamL (r, !b) a * (upar i p + upar i q)) •
          unitConjF (Im.oddFieldL r b a c) ML (PL x) i p q a' b')
        ((PSig).output ((PRo).coupon (.oddField r b))) 0 a c *
        Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c =
      Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c *
        shapeAt Pp.fibre PL (fun x => ML (PL x) i p q) ((PSig).input ((PRo).coupon (.oddField r b))) 1 a c ∧
    shapeAt Pp.fibre PL (fun x => unitConjF (Im.oddFieldR r b a c) MR (PL x) i p q)
        ((PSig).output ((PRo).coupon (.oddField r b))) 0 a c *
        Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c =
      Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c *
        shapeAt Pp.fibre PL (fun x => MR (PL x) i p q) ((PSig).input ((PRo).coupon (.oddField r b))) 1 a c
  oddLeaf : ∀ (r : Fin Lf.period) (b : Bool) (h : RoleParity (physRoleOf T R ((PRo).coupon (.oddLeaf r b))))
    (a c : J₀) (i : Blk) (p q : Fin B),
    Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c *
        shapeAt Pp.fibre PL (fun x a' b' => sgn (lamL (r, b) a * (upar i p + upar i q)) •
            unitConjF (Im.oddLeaf r b a c) ML (PL x) i p q a' b')
          ((PSig).input ((PRo).coupon (.oddLeaf r b))) 1 a c =
      Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c *
        shapeAt Pp.fibre PL (fun x => MR (PL x) i p q) ((PSig).input ((PRo).coupon (.oddLeaf r b))) 1 a c
  block : ∀ (bw : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (h : RoleParity (physRoleOf T R ((PRo).coupon (.block bw)))) (a c : J₀) (i : Blk) (p q : Fin B),
    shapeAt Pp.fibre PL (fun x => ML (PL x) i p q) ((PSig).output ((PRo).coupon (.block bw)))
        ((PRo).words bw).length a c *
        Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c =
      Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c *
        shapeAt Pp.fibre PL (fun x => ML (PL x) i p q) ((PSig).input ((PRo).coupon (.block bw))) 0 a c ∧
    shapeAt Pp.fibre PL (fun x => MR (PL x) i p q) ((PSig).output ((PRo).coupon (.block bw)))
        ((PRo).words bw).length a c *
        Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c =
      Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c *
        shapeAt Pp.fibre PL (fun x => MR (PL x) i p q) ((PSig).input ((PRo).coupon (.block bw))) 0 a c
  exch : ∀ (ℓ : LineLetter Lf.period) (b : Bool) (h : RoleParity (physRoleOf T R ((PRo).coupon (.exch ℓ b))))
    (a c : J₀) (i : Blk) (p q : Fin B),
    shapeAt Pp.fibre PL (fun x a' b' => sgn (lamL ℓ a * (upar i p + upar i q)) •
          unitConjF (Im.exchL ℓ b a c) ML (PL x) i p q a' b')
        ((PSig).output ((PRo).coupon (.exch ℓ b))) 0 a c *
        Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c =
      Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c *
        shapeAt Pp.fibre PL (fun x => ML (PL x) i p q) ((PSig).input ((PRo).coupon (.exch ℓ b))) 1 a c ∧
    shapeAt Pp.fibre PL (fun x a' b' => sgn (lamL ℓ a * (upar i p + upar i q)) •
          unitConjF (Im.exchR ℓ b a c) MR (PL x) i p q a' b')
        ((PSig).output ((PRo).coupon (.exch ℓ b))) 0 a c *
        Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c =
      Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c *
        shapeAt Pp.fibre PL (fun x => MR (PL x) i p q) ((PSig).input ((PRo).coupon (.exch ℓ b))) 1 a c


/-- **The laws of the units of the letters at the coupon maps of the guarded roles with even matrix units**: the laws
of `CouponUnitLaws` without the signs and the parity operators. -/
structure CouponUnitLawsE (Im : GateImpls Blk B Lf.period J₀) : Prop where
  copy : ∀ (h : RoleParity (physRoleOf T R ((PRo).coupon .copy))) (a c : J₀) (i : Blk) (p q : Fin B),
    shapeAt Pp.fibre PL (fun x => MR (PL x) i p q) ((PSig).output ((PRo).coupon .copy)) 1 a c *
        Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c =
      Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c *
        shapeAt Pp.fibre PL (fun x => MR (PL x) i p q) ((PSig).input ((PRo).coupon .copy)) 0 a c ∧
    shapeAt Pp.fibre PL (fun x => MR (PL x) i p q) ((PSig).output ((PRo).coupon .copy)) 0 a c *
        Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c =
      shapeAt Pp.fibre PL (fun x => ML (PL x) i p q) ((PSig).output ((PRo).coupon .copy)) 1 a c *
        Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c
  split : ∀ (b : Bool) (h : RoleParity (physRoleOf T R ((PRo).coupon (.split b)))) (a c : J₀) (i : Blk)
    (p q : Fin B),
    shapeAt Pp.fibre PL (fun x => ML (PL x) i p q) ((PSig).output ((PRo).coupon (.split b))) 0 a c *
        Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c =
      Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c *
        shapeAt Pp.fibre PL (fun x => ML (PL x) i p q) ((PSig).input ((PRo).coupon (.split b))) 0 a c ∧
    shapeAt Pp.fibre PL (fun x => MR (PL x) i p q) ((PSig).output ((PRo).coupon (.split b))) 1 a c *
        Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c =
      Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c *
        shapeAt Pp.fibre PL (fun x => MR (PL x) i p q) ((PSig).input ((PRo).coupon (.split b))) 0 a c ∧
    shapeAt Pp.fibre PL (fun x => MR (PL x) i p q) ((PSig).output ((PRo).coupon (.split b))) 0 a c *
        Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c =
      shapeAt Pp.fibre PL (fun x => ML (PL x) i p q) ((PSig).output ((PRo).coupon (.split b))) 1 a c *
        Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c
  cup : ∀ (b : Bool) (h : RoleParity (physRoleOf T R ((PRo).coupon (.cup b)))) (a c : J₀) (i : Blk) (p q : Fin B),
    shapeAt Pp.fibre PL (fun x => ML (PL x) i p q) ((PSig).output ((PRo).coupon (.cup b))) 0 a c *
        Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c =
      Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c *
        shapeAt Pp.fibre PL (fun x => ML (PL x) i p q) ((PSig).input ((PRo).coupon (.cup b))) 0 a c ∧
    shapeAt Pp.fibre PL (fun x => MR (PL x) i p q) ((PSig).output ((PRo).coupon (.cup b))) 1 a c *
        Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c =
      Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c *
        shapeAt Pp.fibre PL (fun x => MR (PL x) i p q) ((PSig).input ((PRo).coupon (.cup b))) 0 a c ∧
    shapeAt Pp.fibre PL (fun x => MR (PL x) i p q) ((PSig).output ((PRo).coupon (.cup b))) 0 a c *
        Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c =
      shapeAt Pp.fibre PL (fun x => ML (PL x) i p q) ((PSig).output ((PRo).coupon (.cup b))) 1 a c *
        Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c
  cap : ∀ (b : Bool) (h : RoleParity (physRoleOf T R ((PRo).coupon (.cap b)))) (a c : J₀) (i : Blk) (p q : Fin B),
    Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c *
        shapeAt Pp.fibre PL (fun x => MR (PL x) i p q) ((PSig).input ((PRo).coupon (.cap b))) 0 a c =
      Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c *
        shapeAt Pp.fibre PL (fun x => ML (PL x) i p q) ((PSig).input ((PRo).coupon (.cap b))) 1 a c ∧
    Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c *
        shapeAt Pp.fibre PL (fun x => ML (PL x) i p q) ((PSig).input ((PRo).coupon (.cap b))) 0 a c =
      Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c *
        shapeAt Pp.fibre PL (fun x => MR (PL x) i p q) ((PSig).input ((PRo).coupon (.cap b))) 1 a c
  edge : ∀ (b : Bool) (h : RoleParity (physRoleOf T R ((PRo).coupon (.edge b)))) (a c : J₀) (i : Blk) (p q : Fin B),
    shapeAt Pp.fibre PL (fun x => unitConjF (Im.edgeΨ b a c) ML (PL x) i p q) ((PSig).output ((PRo).coupon (.edge b)))
        0 a c *
        Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c =
      Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c *
        shapeAt Pp.fibre PL (fun x => MR (PL x) i q p) ((PSig).input ((PRo).coupon (.edge b))) 0 a c ∧
    shapeAt Pp.fibre PL (fun x => unitConjF (Im.edgeΦ b a c) MR (PL x) i p q) ((PSig).output ((PRo).coupon (.edge b)))
        0 a c *
        Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c =
      Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c *
        shapeAt Pp.fibre PL (fun x => ML (PL x) i q p) ((PSig).input ((PRo).coupon (.edge b))) 0 a c
  evenField : ∀ (r : Fin Lf.period) (h : RoleParity (physRoleOf T R ((PRo).coupon (.evenField r)))) (a c : J₀)
    (i : Blk) (p q : Fin B),
    shapeAt Pp.fibre PL (fun x => unitConjF (Im.evenFieldL r a c) ML (PL x) i p q)
        ((PSig).output ((PRo).coupon (.evenField r))) 0 a c *
        Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c =
      Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c *
        shapeAt Pp.fibre PL (fun x => ML (PL x) i p q) ((PSig).input ((PRo).coupon (.evenField r))) 1 a c ∧
    shapeAt Pp.fibre PL (fun x => unitConjF (Im.evenFieldR r a c) MR (PL x) i p q)
        ((PSig).output ((PRo).coupon (.evenField r))) 0 a c *
        Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c =
      Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c *
        shapeAt Pp.fibre PL (fun x => MR (PL x) i p q) ((PSig).input ((PRo).coupon (.evenField r))) 1 a c
  oddField : ∀ (r : Fin Lf.period) (b : Bool) (h : RoleParity (physRoleOf T R ((PRo).coupon (.oddField r b))))
    (a c : J₀) (i : Blk) (p q : Fin B),
    shapeAt Pp.fibre PL (fun x => unitConjF (Im.oddFieldL r b a c) ML (PL x) i p q)
        ((PSig).output ((PRo).coupon (.oddField r b))) 0 a c *
        Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c =
      Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c *
        shapeAt Pp.fibre PL (fun x => ML (PL x) i p q) ((PSig).input ((PRo).coupon (.oddField r b))) 1 a c ∧
    shapeAt Pp.fibre PL (fun x => unitConjF (Im.oddFieldR r b a c) MR (PL x) i p q)
        ((PSig).output ((PRo).coupon (.oddField r b))) 0 a c *
        Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c =
      Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c *
        shapeAt Pp.fibre PL (fun x => MR (PL x) i p q) ((PSig).input ((PRo).coupon (.oddField r b))) 1 a c
  oddLeaf : ∀ (r : Fin Lf.period) (b : Bool) (h : RoleParity (physRoleOf T R ((PRo).coupon (.oddLeaf r b))))
    (a c : J₀) (i : Blk) (p q : Fin B),
    Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c *
        shapeAt Pp.fibre PL (fun x => unitConjF (Im.oddLeaf r b a c) ML (PL x) i p q)
          ((PSig).input ((PRo).coupon (.oddLeaf r b))) 1 a c =
      Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c *
        shapeAt Pp.fibre PL (fun x => MR (PL x) i p q) ((PSig).input ((PRo).coupon (.oddLeaf r b))) 1 a c
  block : ∀ (bw : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (h : RoleParity (physRoleOf T R ((PRo).coupon (.block bw)))) (a c : J₀) (i : Blk) (p q : Fin B),
    shapeAt Pp.fibre PL (fun x => ML (PL x) i p q) ((PSig).output ((PRo).coupon (.block bw)))
        ((PRo).words bw).length a c *
        Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c =
      Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c *
        shapeAt Pp.fibre PL (fun x => ML (PL x) i p q) ((PSig).input ((PRo).coupon (.block bw))) 0 a c ∧
    shapeAt Pp.fibre PL (fun x => MR (PL x) i p q) ((PSig).output ((PRo).coupon (.block bw)))
        ((PRo).words bw).length a c *
        Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c =
      Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c *
        shapeAt Pp.fibre PL (fun x => MR (PL x) i p q) ((PSig).input ((PRo).coupon (.block bw))) 0 a c
  exch : ∀ (ℓ : LineLetter Lf.period) (b : Bool) (h : RoleParity (physRoleOf T R ((PRo).coupon (.exch ℓ b))))
    (a c : J₀) (i : Blk) (p q : Fin B),
    shapeAt Pp.fibre PL (fun x => unitConjF (Im.exchL ℓ b a c) ML (PL x) i p q)
        ((PSig).output ((PRo).coupon (.exch ℓ b))) 0 a c *
        Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c =
      Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c *
        shapeAt Pp.fibre PL (fun x => ML (PL x) i p q) ((PSig).input ((PRo).coupon (.exch ℓ b))) 1 a c ∧
    shapeAt Pp.fibre PL (fun x => unitConjF (Im.exchR ℓ b a c) MR (PL x) i p q)
        ((PSig).output ((PRo).coupon (.exch ℓ b))) 0 a c *
        Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c =
      Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c *
        shapeAt Pp.fibre PL (fun x => MR (PL x) i p q) ((PSig).input ((PRo).coupon (.exch ℓ b))) 1 a c

/-- **The laws with even matrix units are the laws at the zero parities.** -/
theorem CouponUnitLaws.of_even {Im : GateImpls Blk B Lf.period J₀} (h : CouponUnitLawsE T R F Pp gR hgR ML MR Im) :
    CouponUnitLaws T R F Pp gR hgR ML MR Im (fun _ _ => 0) (fun _ _ _ _ => 0) (fun _ _ => 0) := by
  have g0 : ∀ {m : Type} [Fintype m] [DecidableEq m], gradingOp (fun _ : m => (0 : ZMod 2)) = 1 := by
    intro m _ _
    simp only [gradingOp, SymPlGH.Algebra.Super.sgn_zero, Matrix.diagonal_one]
  have s0 : sgn (0 : ZMod 2) = 1 := SymPlGH.Algebra.Super.sgn_zero
  refine ⟨h.copy, h.split, h.cup, h.cap, fun b hp a c i p q => ?_, fun b hp a c => ?_,
    fun r hp a c i p q => ?_, fun r b hp a c i p q => ?_, fun r b hp a c i p q => ?_, h.block,
    fun ℓ b hp a c i p q => ?_⟩
  · simp only [add_zero, mul_zero, s0, g0, one_smul, Matrix.mul_one]
    exact h.edge b hp a c i p q
  · simp only [g0]
    rw [shapeAt_ones, shapeAt_ones, Matrix.one_mul, Matrix.mul_one]
  · simp only [add_zero, zero_mul, s0, one_smul]
    exact h.evenField r hp a c i p q
  · simp only [add_zero, zero_mul, s0, one_smul]
    exact h.oddField r b hp a c i p q
  · simp only [add_zero, zero_mul, s0, one_smul]
    exact h.oddLeaf r b hp a c i p q
  · simp only [add_zero, zero_mul, s0, one_smul]
    exact h.exch ℓ b hp a c i p q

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

open scoped Notation.CutRowP_CutColP SymPlGH.Evaluation.Ordinary.TypedRecord.Notation.MFr_MTup

/-- **A nonzero entry of the Kronecker operator of blocks of a letter on its word followed by the empty word sits at
live coordinates** when the nonzero entries of the blocks do. -/
theorem readerKron_listEndFib_live (x : Fin (physTables T R).letters)
    (Dm : ∀ b c : J₀, Matrix ((PΦ).Idx (.letter (PL x)) b c) ((PΦ).Idx (.letter (PL x)) b c) ℂ)
    (hD : ∀ b c i j, Dm b c i j ≠ 0 → liveI _ b c i = true ∧ liveI _ b c j = true) (s s' : Fin (pdim PΦ PL x))
    (h : readerKron PΦ PL x (fun b c => listEndFib PΦ b c (Dm b c)) s s' ≠ 0) :
    liveT Pp gg (physLetterT T R) liveI x s = true ∧ liveT Pp gg (physLetterT T R) liveI x s' = true := by
  obtain ⟨a, c, hs, hs', -⟩ := readerKron_ne_zero PΦ PL x _ s s' h
  obtain ⟨⟨⟨b, b'⟩, i⟩, rfl⟩ := (totEquiv PΦ PL x).surjective s
  obtain ⟨⟨⟨d, d'⟩, j⟩, rfl⟩ := (totEquiv PΦ PL x).surjective s'
  rw [coordLabels_totEquiv] at hs hs'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs'
  rw [readerKron_eq_entry PΦ PL x _ _ _ _ _ (coordLabels_totEquiv PΦ PL x _ _ i), kronAt_listEndFib,
    letterCol_mul_conj_apply] at h
  rw [liveT_totEquiv, liveT_totEquiv]
  exact hD _ _ i j h

/-- **A reader whose families have their nonzero entries at coordinates of a pair of blocks** has its nonzero
entries at coordinates of that pair of blocks. -/
theorem readerKron_listEndFib_blk (x : Fin (physTables T R).letters)
    (Dm : ∀ b c : J₀, Matrix ((PΦ).Idx (.letter (PL x)) b c) ((PΦ).Idx (.letter (PL x)) b c) ℂ) (β : Blk × Blk)
    (hD : ∀ b c i j, Dm b c i j ≠ 0 → blkX _ b c i = β ∧ blkX _ b c j = β) (s s' : Fin (pdim PΦ PL x))
    (h : readerKron PΦ PL x (fun b c => listEndFib PΦ b c (Dm b c)) s s' ≠ 0) :
    (coreT Pp gg (physLetterT T R) fam blkX multX x s).2.2.1 = β ∧
      (coreT Pp gg (physLetterT T R) fam blkX multX x s').2.2.1 = β := by
  obtain ⟨a, c, hs, hs', -⟩ := readerKron_ne_zero PΦ PL x _ s s' h
  obtain ⟨⟨⟨b, b'⟩, i⟩, rfl⟩ := (totEquiv PΦ PL x).surjective s
  obtain ⟨⟨⟨d, d'⟩, j⟩, rfl⟩ := (totEquiv PΦ PL x).surjective s'
  rw [coordLabels_totEquiv] at hs hs'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs'
  rw [readerKron_eq_entry PΦ PL x _ _ _ _ _ (coordLabels_totEquiv PΦ PL x _ _ i), kronAt_listEndFib,
    letterCol_mul_conj_apply] at h
  rw [coreT_totEquiv Pp gg (physLetterT T R) fam blkX multX, coreT_totEquiv Pp gg (physLetterT T R) fam blkX multX]
  exact hD _ _ i j h

/-- **The projector of a sort letter taken from its controlled projector** is the Kronecker operator of the components
of the controlled projector in the gauge at the tag, on the word of the letter followed by the empty word. -/
theorem physPtX_eq (x : Fin (physTables T R).letters) (hx : IsSortT PRo x) (v : Fin D) :
    physPtX T R F Pp gg C₀ RQℓ hRQℓ e x v =
      readerKron PΦ PL x (fun b c => listEndFib PΦ b c
        (codeCompOf (CodeFibre.gauge Pp gg C₀) ⟨RQℓ x, (hRQℓ x).mem⟩ b c (e v))) := by
  simp only [physPtX]
  rw [phys_h_pj T R F _ _ RQℓ hRQℓ e _ x 0 hx]
  congr 1
  funext b c
  rw [physQc_eq, tagPointAt_one_fst]
  rfl

/-- **The projector of a letter taken from its controlled projector keeps the labels.** -/
theorem physPtX_labels (x : Fin (physTables T R).letters) (v : Fin D) (s s' : Fin (pdim PΦ PL x))
    (h : physPtX T R F Pp gg C₀ RQℓ hRQℓ e x v s s' ≠ 0) : coordLabels PΦ PL x s = coordLabels PΦ PL x s' :=
  phys_h_pl T R F PΦ (CodeFibre.gauge Pp gg C₀) RQℓ hRQℓ e (fun _ : Fin 1 => v) x 0 s s' h

include hexM hinjA hinjX hL in
/-- **The units of the row slots commute with the projector of a typed `X` taken from its controlled projector** when
the components of the controlled projector commute with the left units of the letter (`hQL`). -/
theorem physPtX_cutRow_comm
    (hQL : ∀ (o : Bool) (v : Fin D) (i : Blk) (r s : Fin B) (b c : J₀),
      ML (PL ((PRo).letter (.odd o))) i r s b c * codeCompOf C₀ ⟨RQℓ ((PRo).letter (.odd o)), (hRQℓ _).mem⟩ b c (e v) =
        codeCompOf C₀ ⟨RQℓ ((PRo).letter (.odd o)), (hRQℓ _).mem⟩ b c (e v) * ML (PL ((PRo).letter (.odd o))) i r s b c)
    (o : Bool) (v : Fin D) (i : Blk) (r s : Fin B) :
    letterOps (ActsT PRo) CutRowP i r s ((PRo).letter (.odd o)) *
        physPtX T R F Pp gg C₀ RQℓ hRQℓ e ((PRo).letter (.odd o)) v =
      physPtX T R F Pp gg C₀ RQℓ hRQℓ e ((PRo).letter (.odd o)) v *
        letterOps (ActsT PRo) CutRowP i r s ((PRo).letter (.odd o)) := by
  rw [physPtX_eq T R F Pp gg C₀ RQℓ hRQℓ e _ (isSortT_odd PRo o) v]
  refine cutRow_comm_readerKron PRo Pp gg (physLetterT T R) fam rowI colI blkX multX liveI ML hexM hinjA hinjX hL _
    (Or.inr ⟨o, rfl⟩) _ (fun i r s b c => ?_) i r s
  rw [codeCompOf_gauge]
  exact conj_comm_of_comm _ _ _ (gg.U_unitary _ b c).1 (hQL o v i r s b c)

include hexM hinjA hinjX hR in
/-- **The units of the column slots commute with the projector of a typed `X` taken from its controlled projector**
when the components of the controlled projector commute with the right units of the letter (`hQR`). -/
theorem physPtX_cutCol_comm
    (hQR : ∀ (o : Bool) (v : Fin D) (i : Blk) (r s : Fin B) (b c : J₀),
      MR (PL ((PRo).letter (.odd o))) i r s b c * codeCompOf C₀ ⟨RQℓ ((PRo).letter (.odd o)), (hRQℓ _).mem⟩ b c (e v) =
        codeCompOf C₀ ⟨RQℓ ((PRo).letter (.odd o)), (hRQℓ _).mem⟩ b c (e v) * MR (PL ((PRo).letter (.odd o))) i r s b c)
    (o : Bool) (v : Fin D) (i : Blk) (r s : Fin B) :
    letterOps (ActsT PRo) CutColP i r s ((PRo).letter (.odd o)) *
        physPtX T R F Pp gg C₀ RQℓ hRQℓ e ((PRo).letter (.odd o)) v =
      physPtX T R F Pp gg C₀ RQℓ hRQℓ e ((PRo).letter (.odd o)) v *
        letterOps (ActsT PRo) CutColP i r s ((PRo).letter (.odd o)) := by
  rw [physPtX_eq T R F Pp gg C₀ RQℓ hRQℓ e _ (isSortT_odd PRo o) v]
  refine cutCol_comm_readerKron PRo Pp gg (physLetterT T R) fam rowI colI blkX multX liveI MR hexM hinjA hinjX hR _
    (Or.inr ⟨o, rfl⟩) _ (fun i r s b c => ?_) i r s
  rw [codeCompOf_gauge]
  exact conj_comm_of_comm _ _ _ (gg.U_unitary _ b c).1 (hQR o v i r s b c)

open scoped Notation.HKP_HKPB_etc


/-- The conjugate of a scaled product by a unitary is the scaled product of the conjugates. -/
theorem gaugeConj_smul_mul {m : Type} [Fintype m] [DecidableEq m] (U X Y : Matrix m m ℂ) (hU : Uᴴ * U = 1) (k : ℂ) :
    U * (k • (X * Y)) * Uᴴ = k • (U * X * Uᴴ * (U * Y * Uᴴ)) := by
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul]

/-- **A power of the parity operator of a letter in the gauge** is the power of the diagonal sign of the coordinate
parity read through the letter columns, when the parity operator is. -/
theorem gaugeConj_parPow (parP : ∀ y (a b : J₀), Rg.Idx (.letter y) a b → ZMod 2)
    (Γc : ∀ x : Fin (physTables T R).letters, Fin (pdim PΦ PL x) → ZMod 2)
    (hgΓ : ∀ x a b, gg.U (.letter (PL x)) a b * gradingOp (parP (PL x) a b) * (gg.U (.letter (PL x)) a b)ᴴ =
      colBlocks PΦ PL (fun x => gradingOp (Γc x)) x a b) (e : ZMod 2) (x : Fin (physTables T R).letters)
    (a b : J₀) :
    gg.U (.letter (PL x)) a b * gradingOp (fun s => e * parP (PL x) a b s) * (gg.U (.letter (PL x)) a b)ᴴ =
      colBlocks PΦ PL (parDiag Γc e) x a b := by
  have h3 : e = 0 ∨ e = 1 := by revert e; decide
  rcases h3 with rfl | rfl
  · have h1 : gradingOp (fun s : Rg.Idx (.letter (PL x)) a b => (0 : ZMod 2) * parP (PL x) a b s) = 1 := by
      simp only [zero_mul, gradingOp, SymPlGH.Algebra.Super.sgn_zero, Matrix.diagonal_one]
    have h2 : parDiag Γc 0 x = 1 := by
      show gradingOp (fun t => (0 : ZMod 2) * Γc x t) = 1
      simp only [zero_mul, gradingOp, SymPlGH.Algebra.Super.sgn_zero, Matrix.diagonal_one]
    rw [h1, Matrix.mul_one, (gg.U_unitary _ a b).2]
    show 1 = (letterCol PΦ PL x a b)ᴴ * parDiag Γc 0 x * letterCol PΦ PL x a b
    rw [h2, letterCol_conj_one]
  · have h1 : (fun s : Rg.Idx (.letter (PL x)) a b => (1 : ZMod 2) * parP (PL x) a b s) = parP (PL x) a b := by
      funext s
      rw [one_mul]
    have h2 : parDiag Γc 1 = fun x => gradingOp (Γc x) := by
      funext x
      show gradingOp (fun t => (1 : ZMod 2) * Γc x t) = _
      simp only [one_mul]
    rw [h1, h2]
    exact hgΓ x a b

/-- The gauge of a scaled image of the units times a power of the parity operator. -/
theorem gaugeFam_edge (parP : ∀ y (a b : J₀), Rg.Idx (.letter y) a b → ZMod 2)
    (Γc : ∀ x : Fin (physTables T R).letters, Fin (pdim PΦ PL x) → ZMod 2)
    (hgΓ : ∀ x a b, gg.U (.letter (PL x)) a b * gradingOp (parP (PL x) a b) * (gg.U (.letter (PL x)) a b)ᴴ =
      colBlocks PΦ PL (fun x => gradingOp (Γc x)) x a b) (J : UnitImpl Blk B)
    (Hm : ∀ y : PLetter Lf.period, Blk → Fin B → Fin B → ∀ a b : J₀, Matrix (Rg.Idx (.letter y) a b)
      (Rg.Idx (.letter y) a b) ℂ) (i : Blk) (p q : Fin B) (e : ZMod 2) (k : ℂ) :
    (fun x a b => gg.U (.letter (PL x)) a b *
        (k • (unitConjF J Hm (PL x) i p q a b * gradingOp fun s => e * parP (PL x) a b s)) *
        (gg.U (.letter (PL x)) a b)ᴴ) =
      fun x a b => k • (gUnits gg (physLetterT T R) (unitConjF J Hm) i p q x a b *
        colBlocks PΦ PL (parDiag Γc e) x a b) := by
  funext x a b
  rw [gaugeConj_smul_mul _ _ _ (gg.U_unitary _ a b).1, gaugeConj_parPow T R F Pp gg parP Γc hgΓ e x a b]
  rfl

/-- The gauge of the parity operator of the letters. -/
theorem gaugeFam_par (parP : ∀ y (a b : J₀), Rg.Idx (.letter y) a b → ZMod 2)
    (Γc : ∀ x : Fin (physTables T R).letters, Fin (pdim PΦ PL x) → ZMod 2)
    (hgΓ : ∀ x a b, gg.U (.letter (PL x)) a b * gradingOp (parP (PL x) a b) * (gg.U (.letter (PL x)) a b)ᴴ =
      colBlocks PΦ PL (fun x => gradingOp (Γc x)) x a b) :
    (fun x a b => gg.U (.letter (PL x)) a b * gradingOp (parP (PL x) a b) * (gg.U (.letter (PL x)) a b)ᴴ) =
      colBlocks PΦ PL (parDiag Γc 1) := by
  funext x a b
  rw [← gaugeConj_parPow T R F Pp gg parP Γc hgΓ 1 x a b]
  simp only [one_mul]

/-- The gauge of a scaled image of the units. -/
theorem gaugeFam_line (J : UnitImpl Blk B)
    (Hm : ∀ y : PLetter Lf.period, Blk → Fin B → Fin B → ∀ a b : J₀, Matrix (Rg.Idx (.letter y) a b)
      (Rg.Idx (.letter y) a b) ℂ) (i : Blk) (p q : Fin B) (k : ℂ) :
    (fun x a b => gg.U (.letter (PL x)) a b * (k • unitConjF J Hm (PL x) i p q a b) * (gg.U (.letter (PL x)) a b)ᴴ) =
      fun x a b => k • gUnits gg (physLetterT T R) (unitConjF J Hm) i p q x a b := by
  funext x a b
  rw [Matrix.mul_smul, Matrix.smul_mul]
  rfl

include hexM hinjA hinjX hL hR hliveA hptXlive in
/-- **The conditions of the role atoms of the physical record tables at the cut with matrix
indices** (for Lemma 17.27): the letters read off the blocks of the tags, on the frames at the cut
with matrix indices, with the strand
parities `parS` read from the slot parities `parI` (`hpar`, `hpE`, `hpA`, `hp0`, `hpU`), at the configured data
`physKindG`, when the implementers of the gates are homogeneous (`hIm`), the gauge carries the parity operator of the
letters to the diagonal sign of a coordinate parity `Γc` (`hgΓ`) commuting with the projectors of the tags (`hΓt`) and
on the typed `X` the parity of its two indices and its multiplicity slot (`hΓX`), the reader projectors are the
projectors of the gauge (`hPj`, `hPgj`), the projectors of a typed `X` step the labels by their tags (`hptX`), keep the
labels (`hptXl`), commute with the units of the slots (`hXr`, `hXc`) and lie on the pair of blocks of their tags
(`hptXblk`), the coupon maps of the guarded roles carry the units of their letters through the implementers of their
gates (`hU`), the configured blocks keep the grade laws (`hGL`), the root writes at the unit transition (`hroot`) and
the coefficients are field elements (`hCI`); the positions of the code legs are below the number of tags
(`physRole_idx_lt`). -/
theorem physRoleCondsL_gaugeM [Fintype Gl] [Fintype Blk] (hO : OpsLiteral C O)
    (hcomp : ∀ (x : Fin (physTables T R).letters) (v : Fin D) (b c : J₀),
      codeCompOf C ⟨rdℓ x, (hrdℓ x).mem⟩ b c (e v) = rdF x v b c)
    (hPj : ∀ {k : ℕ} (z : Fin k → Fin D), physPj T R F PΦ C RQℓ hRQℓ e z = ptAt PΦ PL PPt (List.ofFn z))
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
      upar ((CutRowP _ (Or.inr ⟨b, rfl⟩)).blk t) ((CutRowP _ (Or.inr ⟨b, rfl⟩)).idx t) +
      upar ((CutColP _ (Or.inr ⟨b, rfl⟩)).blk t) ((CutColP _ (Or.inr ⟨b, rfl⟩)).idx t) +
        parI (tupT PΦ PL (sOf PRo) MTup ((PRo).letter (.odd b)) t
        ⟨if b then 2 else 1, by have := sOf_odd PRo b; split <;> omega⟩))
    (hGL : GuardLaws PRo (physRoleOf T R) tagTr lineR PPt PPt PFam)
    (hroot : ∀ (l : J₀) o i, rootBlk PRo PFam l o i ≠ 0 → ∀ c ∈ tupStrands crd MFr MTup o, ∃ j, c = crd (1, j))
    (hCI : CoefInclusion PRo (physRoleOf T R) PΦ PL R.L.complexEmbedding PPt PPt PFam)
    (G : NonemptyConnectedPublicGraphInput) :
    RoleCondsL PRo (physRoleOf T R) tagTr lineR trXL crd
      (keyFrL R.L.complexEmbedding crd parS PK MFr MTup)
      (keyFrRL tagTr (trXv tagTr trXL) R.L.complexEmbedding crd PK MFr MTup) frSh
      (keyPlainML R.L.complexEmbedding crd parS PK MFr MTup) R.σ parS
      (κ := R.L.complexEmbedding) (e := e)
      {a | a ∈ compiledAtomsS PRo (stdConfig (PRo).words)
        (compiledGroupsOf Lf.toPeriodicLift.period_pos (PRo).words physCollect (physCode G))}
      (tagCount (compiledExprOf PRo Lf.toPeriodicLift.period_pos physCollect (physCode G))) MFr
      (fun a => (physKindG T R F PΦ C O RQℓ hRQℓ RGℓ hRGℓ gR hgR hzero rdℓ hrdℓ hO a).legs)
      (fun a => (physKindG T R F PΦ C O RQℓ hRQℓ RGℓ hRGℓ gR hgR hzero rdℓ hrdℓ hO a).idx)
      (fun a => (physKindG T R F PΦ C O RQℓ hRQℓ RGℓ hRGℓ gR hgR hzero rdℓ hrdℓ hO a).Ψ) := by
  have TC := cut_tag_coords_m PRo tagTr lineR trXL Pp gg (physLetterT T R) Tf grOf tagged fam mult tagIx enc rowI colI
    blkX multX encA encE encX ιA ptX H hinjA hinjX hptX
  have hPgl := gaugePt_labels PRo Pp gg (physLetterT T R) fam tagIx ptX hptXl
  have hPgR := cutRow_comm_gaugePt PRo Pp gg (physLetterT T R) fam tagIx rowI colI blkX multX liveI ptX hexM hinjA
    hinjX hXr
  have hPgC := cutCol_comm_gaugePt PRo Pp gg (physLetterT T R) fam tagIx rowI colI blkX multX liveI ptX hexM hinjA
    hinjX hXc
  have hHm := fun k => UnitImpl.homog_of_deg (Im.at k) upar (wIm k) (hIm k)
  have hEd := fun (b : Bool) (v v₁ v₂ : Fin D) (l : J₀) => (HKP edge_hkW_par) upar Γc hΓt hΓt R.L.complexEmbedding b
    (Im.edgeΨ b l (EKP (.edge b) (v, v₁, v₂) l)) (Im.edgeΦ b l (EKP (.edge b) (v, v₁, v₂) l)) blkXv hptXblk v v₁ v₂ l
    (wIm (.inl (b, l, EKP (.edge b) (v, v₁, v₂) l))) (wIm (.inr (.inl (b, l, EKP (.edge b) (v, v₁, v₂) l))))
    (hHm (.inl (b, l, EKP (.edge b) (v, v₁, v₂) l))).1 (hHm (.inl (b, l, EKP (.edge b) (v, v₁, v₂) l))).2
    (hHm (.inr (.inl (b, l, EKP (.edge b) (v, v₁, v₂) l)))).1 (hHm (.inr (.inl (b, l, EKP (.edge b) (v, v₁, v₂) l)))).2
    parI (hΓX b)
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
    (fun z r => by
      have h := FCm (fun x a' b' => gradingOp (parP (PL x) a' b')) (fun x a' b' => gradingOp (parP (PL x) a' b'))
        0 0 (.edge b) z r l (EKP (.edge b) (v, v₁, v₂) l) (fun h => hU.edgeEven b h _ _)
      rwa [gaugeFam_par T R F Pp gg parP Γc hgΓ] at h)
    parS hpar hpE (fun t _ => hpU b t)
  have hEv := fun (r₀ : Fin Lf.period) (v v₁ v₂ : Fin D) (l : J₀) => (HKP evenField_hkW_par) upar r₀
    (Im.evenFieldL r₀ l (EKP (.evenField r₀) (v, v₁, v₂) l)) (Im.evenFieldR r₀ l (EKP (.evenField r₀) (v, v₁, v₂) l))
    v v₁ v₂ l (lamL (r₀, false) l) (wIm (.inr (.inr (.inr (.inr (.inl (r₀, l, EKP (.evenField r₀) (v, v₁, v₂) l)))))))
    (hHm (.inr (.inr (.inr (.inr (.inl (r₀, l, EKP (.evenField r₀) (v, v₁, v₂) l))))))).1
    (hHm (.inr (.inr (.inr (.inr (.inl (r₀, l, EKP (.evenField r₀) (v, v₁, v₂) l))))))).2
    blkA hblkA parI (fun l' r => hpA l' _ r) (fun z r i p q => by
      have h1 := FCm (fun x a' b' => sgn (lamL (r₀, false) l * (upar i p + upar i q)) •
          unitConjF (Im.evenFieldL r₀ l (EKP (.evenField r₀) (v, v₁, v₂) l)) ML (PL x) i p q a' b')
        (fun x => ML (PL x) i p q) 0 1 (.evenField r₀) z r l (EKP (.evenField r₀) (v, v₁, v₂) l)
          (fun h => (hU.evenField r₀ h _ _ i p q).1)
      rw [gaugeFam_line T R F gg] at h1
      exact ⟨h1, FCm (fun x => unitConjF (Im.evenFieldR r₀ l (EKP (.evenField r₀) (v, v₁, v₂) l)) MR (PL x) i p q)
        (fun x => MR (PL x) i p q) 0 1 (.evenField r₀) z r l (EKP (.evenField r₀) (v, v₁, v₂) l)
          (fun h => (hU.evenField r₀ h _ _ i p q).2)⟩)
  have hOd := fun (r₀ : Fin Lf.period) (b : Bool) (v v₁ v₂ : Fin D) (l : J₀) => (HKP oddField_hkW_par) upar
    r₀ b (Im.oddFieldL r₀ b l (EKP (.oddField r₀ b) (v, v₁, v₂) l))
    (Im.oddFieldR r₀ b l (EKP (.oddField r₀ b) (v, v₁, v₂) l)) blkXv hptXblk v v₁ v₂ l (lamL (r₀, !b) l)
    (wIm (.inr (.inr (.inr (.inr (.inr (.inr (.inl (r₀, b, l, EKP (.oddField r₀ b) (v, v₁, v₂) l)))))))))
    (hHm (.inr (.inr (.inr (.inr (.inr (.inr (.inl (r₀, b, l, EKP (.oddField r₀ b) (v, v₁, v₂) l))))))))).1
    (hHm (.inr (.inr (.inr (.inr (.inr (.inr (.inl (r₀, b, l, EKP (.oddField r₀ b) (v, v₁, v₂) l))))))))).2
    parI hpE (fun z r i p q => by
      have h1 := FCm (fun x a' b' => sgn (lamL (r₀, !b) l * (upar i p + upar i q)) •
          unitConjF (Im.oddFieldL r₀ b l (EKP (.oddField r₀ b) (v, v₁, v₂) l)) ML (PL x) i p q a' b')
        (fun x => ML (PL x) i p q) 0 1 (.oddField r₀ b) z r l (EKP (.oddField r₀ b) (v, v₁, v₂) l)
          (fun h => (hU.oddField r₀ b h _ _ i p q).1)
      rw [gaugeFam_line T R F gg] at h1
      exact ⟨h1, FCm (fun x => unitConjF (Im.oddFieldR r₀ b l (EKP (.oddField r₀ b) (v, v₁, v₂) l)) MR (PL x) i p q)
        (fun x => MR (PL x) i p q) 0 1 (.oddField r₀ b) z r l (EKP (.oddField r₀ b) (v, v₁, v₂) l)
          (fun h => (hU.oddField r₀ b h _ _ i p q).2)⟩)
  have hLf := fun (r₀ : Fin Lf.period) (b : Bool) (v v₁ v₂ : Fin D) (l : J₀) => (HKP oddLeaf_hkW_par) upar
    r₀ b (Im.oddLeaf r₀ b l (EKP (.oddLeaf r₀ b) (v, v₁, v₂) l)) blkXv hptXblk v v₁ v₂ l (lamL (r₀, b) l)
    (wIm (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (r₀, b, l, EKP (.oddLeaf r₀ b) (v, v₁, v₂) l))))))))))
    (hHm (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (r₀, b, l, EKP (.oddLeaf r₀ b) (v, v₁, v₂) l)))))))))).1
    (hHm (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (r₀, b, l, EKP (.oddLeaf r₀ b) (v, v₁, v₂) l)))))))))).2
    parI hpE (fun z r i p q => by
      have h1 := FIn (fun x a' b' => sgn (lamL (r₀, b) l * (upar i p + upar i q)) •
          unitConjF (Im.oddLeaf r₀ b l (EKP (.oddLeaf r₀ b) (v, v₁, v₂) l)) ML (PL x) i p q a' b')
        (fun x => MR (PL x) i p q) 1 1 (.oddLeaf r₀ b) z r l (EKP (.oddLeaf r₀ b) (v, v₁, v₂) l)
          (fun h => hU.oddLeaf r₀ b h _ _ i p q)
      rwa [gaugeFam_line T R F gg] at h1)
  have hEx := fun (ℓ : LineLetter Lf.period) (b : Bool) (v v₁ v₂ : Fin D) (l : J₀) =>
    (HKP exch_hkW_plain) upar ℓ b (Im.exchL ℓ b l (EKP (.exch ℓ b) (v, v₁, v₂) l))
    (Im.exchR ℓ b l (EKP (.exch ℓ b) (v, v₁, v₂) l)) blkXv hptXblk v v₁ v₂ l (lamL ℓ l)
    (wIm (.inr (.inr (.inl (ℓ, b, l, EKP (.exch ℓ b) (v, v₁, v₂) l)))))
    (wIm (.inr (.inr (.inr (.inl (ℓ, b, l, EKP (.exch ℓ b) (v, v₁, v₂) l))))))
    (hHm (.inr (.inr (.inl (ℓ, b, l, EKP (.exch ℓ b) (v, v₁, v₂) l))))).1
    (hHm (.inr (.inr (.inl (ℓ, b, l, EKP (.exch ℓ b) (v, v₁, v₂) l))))).2
    (hHm (.inr (.inr (.inr (.inl (ℓ, b, l, EKP (.exch ℓ b) (v, v₁, v₂) l)))))).1
    (hHm (.inr (.inr (.inr (.inl (ℓ, b, l, EKP (.exch ℓ b) (v, v₁, v₂) l)))))).2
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
    parI hpE
  have hExS : ∀ (ℓ : LineLetter Lf.period) (b : Bool)
      (i : WordIdx (pdim PΦ PL) ((withReaders PSig).input (Fin.castAdd _ ((PRo).coupon (.exch ℓ b))))),
      R.L.complexEmbedding (exchSg parS (tupStrands crd MFr MTup i)) = 1 := fun ℓ b i => by
    rw [exchSg_eq_one_of_line crd parS ((PRo).letter (CompiledLetter.ofLine ℓ)) (sOf_ofLine PRo ℓ)
      (fun t j => cutM_lineTup PRo Pp gg (physLetterT T R) fam mult enc rowI colI blkX multX encA encE encX ιA ℓ t j)
      (fun g => (hpar g 0).trans hp0) _ ⟨_, exch_input PRo ℓ b⟩ i, map_one]
  have hExK : ∀ (ℓ : LineLetter Lf.period) (b : Bool) (v v₁ v₂ : Fin D) (l : J₀),
      (fun o i => R.L.complexEmbedding (exchSg parS (tupStrands crd MFr MTup i)) *
        guardBlk PRo (physRoleOf T R) tagTr lineR PΦ (physLetterT T R) PPt PPt PFam (.exch ℓ b) (v, v₁, v₂) l o i) =
      fun o i => guardBlk PRo (physRoleOf T R) tagTr lineR PΦ (physLetterT T R) PPt PPt PFam (.exch ℓ b)
        (v, v₁, v₂) l o i := fun ℓ b v v₁ v₂ l => by
    funext o i
    rw [hExS ℓ b i, one_mul]
  refine roleCondsL_of_tagsK PRo (physRoleOf T R) tagTr lineR trXL PΦ (physLetterT T R) R.L.complexEmbedding crd
    PPt PPt PFam (tagSwapU PRo (physRoleOf T R) lineR PΦ (physLetterT T R) PPt PPt PFam)
    (tagBlockU PRo (physRoleOf T R) tagTr PΦ (physLetterT T R) PPt PPt PFam) (fun _ _ => (0, 0)) frSh R.σ
    parS (physRoles_roleOf_coupon T R)
    (cutFrM_B PRo tagTr lineR trXL Pp gg (physLetterT T R) Tf grOf tagged fam mult tagIx enc rowI colI blkX multX
      encA encE encX ιA H hinjA hinjX)
    (cutM_htotL PRo tagTr lineR trXL Pp gg (physLetterT T R) Tf grOf tagged fam mult tagIx enc rowI colI blkX multX
      encA encE encX ιA H hinjA hinjX)
    (fun _ _ _ _ _ => Iff.rfl) TC H.lines
    (pg_supp_of_eq PRo tagTr PΦ (physLetterT T R) PPt PPt trXL TC fun _ => rfl) hGL hroot
    (fun t a _ => physHΨ_gauge T R F Pp gg C O RQℓ hRQℓ RGℓ hRGℓ gR hgR hzero rdF rdℓ hrdℓ e fam tagIx ptX hO
      hcomp hPj hPgj t a)
    (physFam_coupon_free T R F PΦ gR hgR rdF) hCI
    (physRole_idx_lt T R F Pp gg C O RQℓ hRQℓ RGℓ hRGℓ gR hgR hzero rdℓ hrdℓ hO G)
    (fun v v₁ v₂ l => (HKP copy_hkM) (fun z r a c i p q =>
      ⟨FCm (fun x => MR (PL x) i p q) (fun x => MR (PL x) i p q) 1 0 .copy z r a c (fun h => (hU.copy h a c i p q).1),
      FOut (fun x => MR (PL x) i p q) (fun x => ML (PL x) i p q) 0 1 .copy z r a c
        (fun h => (hU.copy h a c i p q).2)⟩) v v₁ v₂ l)
    (fun b v v₁ v₂ l => (HKPB split_hkM) b (fun z r a c i p q =>
      ⟨FCm (fun x => ML (PL x) i p q) (fun x => ML (PL x) i p q) 0 0 (.split b)
        z r a c (fun h => (hU.split b h a c i p q).1),
      FCm (fun x => MR (PL x) i p q) (fun x => MR (PL x) i p q) 1 0 (.split b)
        z r a c (fun h => (hU.split b h a c i p q).2.1),
      FOut (fun x => MR (PL x) i p q) (fun x => ML (PL x) i p q) 0 1 (.split b)
        z r a c (fun h => (hU.split b h a c i p q).2.2)⟩) v v₁ v₂ l)
    (fun b v v₁ v₂ l => (HKPB cup_hkM) b (fun z r a c i p q =>
      ⟨FCm (fun x => ML (PL x) i p q) (fun x => ML (PL x) i p q) 0 0 (.cup b)
        z r a c (fun h => (hU.cup b h a c i p q).1),
      FCm (fun x => MR (PL x) i p q) (fun x => MR (PL x) i p q) 1 0 (.cup b)
        z r a c (fun h => (hU.cup b h a c i p q).2.1),
      FOut (fun x => MR (PL x) i p q) (fun x => ML (PL x) i p q) 0 1 (.cup b)
        z r a c (fun h => (hU.cup b h a c i p q).2.2)⟩) v v₁ v₂ l)
    (fun b v v₁ v₂ l => (HKPB cap_hkM) b (fun z r a c i p q =>
      ⟨FIn (fun x => MR (PL x) i p q) (fun x => ML (PL x) i p q) 0 1 (.cap b)
        z r a c (fun h => (hU.cap b h a c i p q).1),
      FIn (fun x => ML (PL x) i p q) (fun x => MR (PL x) i p q) 0 1 (.cap b)
        z r a c (fun h => (hU.cap b h a c i p q).2)⟩) v v₁ v₂ l)
    cutEdgeKeys cutEdgeKeys_carrier (fun b v v₁ v₂ l => (hEd b v v₁ v₂ l).1) (fun b v v₁ v₂ l => (hEd b v v₁ v₂ l).2)
    (fun _ j => j = 1 ∨ j = 0 ∨ j = 2) (fun _ => Or.inr (Or.inl rfl)) (fun r₀ v v₁ v₂ l => (hEv r₀ v v₁ v₂ l).1)
    (fun r₀ v v₁ v₂ l => (hEv r₀ v v₁ v₂ l).2)
    (fun _ _ j => j = 1 ∨ j = 3 ∨ j = 2) (fun _ _ => Or.inr (Or.inl rfl))
    (fun r₀ b v v₁ v₂ l => (hOd r₀ b v v₁ v₂ l).1) (fun r₀ b v v₁ v₂ l => (hOd r₀ b v v₁ v₂ l).2)
    (fun _ _ j => j = 1 ∨ j = 2) (fun _ _ => Or.inl rfl)
    (fun r₀ b v v₁ v₂ l => (hLf r₀ b v v₁ v₂ l).1) (fun r₀ b v v₁ v₂ l => (hLf r₀ b v v₁ v₂ l).2)
    cutExchKeys cutExchKeys_carrier (fun ℓ b v v₁ v₂ l => by rw [hExK]; exact (hEx ℓ b v v₁ v₂ l).1)
    (fun ℓ b v v₁ v₂ l => by rw [hExK]; exact (hEx ℓ b v v₁ v₂ l).2)

include hexM hinjA hinjX hL hR hliveA in
/-- **The conditions of the reader atoms of the physical record tables at the cut with matrix
indices** (Lemma 17.27): the letters read off the blocks of the tags, on the frames at the cut with
matrix indices, with the strand
parities `parS`, at the configured data `physKindG`, when the reader projectors are the
projectors of the gauge (`hPj`, `hPgj`), the families of the readers of the sort letters other than a typed `X` are the
gauged families of their tags (`hrdA`), those of a typed `X` vanish off the step of the label by the tag (`hrdX`),
commute with the units of the letter in the gauge (`hrdXL`, `hrdXR`) and vanish off its live coordinates (`hrdXlive`),
the transitions of the frames of `X` step the labels as the tags do (`htrXL`), the projectors of a typed `X` step the
labels by their tags (`hptX`), keep the labels (`hptXl`) and commute with the units of the column slots (`hXc`), and
the coefficients are field elements (`hCI`); the positions of the code legs are below the number of tags
(`physReader_idx_lt`). -/
theorem physReaderCondsL_gaugeM (hO : OpsLiteral C O)
    (hcomp : ∀ (x : Fin (physTables T R).letters) (v : Fin D) (b c : J₀),
      codeCompOf C ⟨rdℓ x, (hrdℓ x).mem⟩ b c (e v) = rdF x v b c)
    (hPj : ∀ {k : ℕ} (z : Fin k → Fin D), physPj T R F PΦ C RQℓ hRQℓ e z = ptAt PΦ PL PPt (List.ofFn z))
    (hPgj : ∀ {k : ℕ} (z : Fin k → Fin D) (t : ℕ),
      physPj T R F PΦ C RGℓ hRGℓ e z ((PRo).letter .even) t = ptAt PΦ PL PPt (List.ofFn z) ((PRo).letter .even) t)
    (hrdA : ∀ (x : Fin (physTables T R).letters) (v : Fin D) (b c : J₀), IsSortT PRo x →
      (∀ o, (PRo).letter (.odd o) ≠ x) → rdF x v b c = gaugeRd gg (physLetterT T R) Tf tagIx x v b c)
    (hrdX : ∀ (o : Bool) (v : Fin D) (l c : J₀), c ≠ tagTr v • l → rdF ((PRo).letter (.odd o)) v l c = 0)
    (hrdXL : ∀ (o : Bool) (v : Fin D) (i : Blk) (r s : Fin B) (b c : J₀),
      gUnits gg (physLetterT T R) ML i r s ((PRo).letter (.odd o)) b c * rdF ((PRo).letter (.odd o)) v b c =
        rdF ((PRo).letter (.odd o)) v b c * gUnits gg (physLetterT T R) ML i r s ((PRo).letter (.odd o)) b c)
    (hrdXR : ∀ (o : Bool) (v : Fin D) (i : Blk) (r s : Fin B) (b c : J₀),
      gUnits gg (physLetterT T R) MR i r s ((PRo).letter (.odd o)) b c * rdF ((PRo).letter (.odd o)) v b c =
        rdF ((PRo).letter (.odd o)) v b c * gUnits gg (physLetterT T R) MR i r s ((PRo).letter (.odd o)) b c)
    (hrdXlive : ∀ (o : Bool) (v : Fin D) (b c : J₀) (i j : Rg.Idx (.letter (PL ((PRo).letter (.odd o)))) b c),
      rdF ((PRo).letter (.odd o)) v b c i j ≠ 0 → liveI _ b c i = true ∧ liveI _ b c j = true)
    (blkXv : Bool → Fin D → Blk × Blk)
    (hrdXblk : ∀ (o : Bool) (v : Fin D) (b c : J₀) (i j : Rg.Idx (.letter (PL ((PRo).letter (.odd o)))) b c),
      rdF ((PRo).letter (.odd o)) v b c i j ≠ 0 → blkX _ b c i = blkXv o v ∧ blkX _ b c j = blkXv o v)
    (htrXL : ∀ o (l : J₀) v, trXv tagTr trXL o l v • l = tagTr v • l)
    (hptX : ∀ b v s, InSupp (ptX ((PRo).letter (.odd b)) v) s →
      (coordLabels PΦ PL ((PRo).letter (.odd b)) s).2 = tagTr v • (coordLabels PΦ PL ((PRo).letter (.odd b)) s).1)
    (hptXl : ∀ b v s s', ptX ((PRo).letter (.odd b)) v s s' ≠ 0 →
      coordLabels PΦ PL ((PRo).letter (.odd b)) s = coordLabels PΦ PL ((PRo).letter (.odd b)) s')
    (hXc : ∀ b v i r s, letterOps (ActsT PRo) CutColP i r s ((PRo).letter (.odd b)) * ptX ((PRo).letter (.odd b)) v =
      ptX ((PRo).letter (.odd b)) v * letterOps (ActsT PRo) CutColP i r s ((PRo).letter (.odd b)))
    (hCI : CoefInclusion PRo (physRoleOf T R) PΦ PL R.L.complexEmbedding PPt PPt PFam)
    (frSh : Slot Lf.period (physTables T R).letters (physTables T R).signature.coupons → Config D → J₀ → ZMod 2)
    (parS : Fin sd → ZMod 2) (G : NonemptyConnectedPublicGraphInput) :
    ReaderCondsL PRo (physRoleOf T R) tagTr lineR trXL crd
      (keyFrL R.L.complexEmbedding crd parS PK MFr MTup)
      (keyFrRL tagTr (trXv tagTr trXL) R.L.complexEmbedding crd PK MFr MTup) frSh
      (keyPlainML R.L.complexEmbedding crd parS PK MFr MTup) R.σ parS
      (κ := R.L.complexEmbedding) (e := e)
      {a | a ∈ compiledAtomsS PRo (stdConfig (PRo).words)
        (compiledGroupsOf Lf.toPeriodicLift.period_pos (PRo).words physCollect (physCode G))}
      (tagCount (compiledExprOf PRo Lf.toPeriodicLift.period_pos physCollect (physCode G))) MFr
      (fun a => (physKindG T R F PΦ C O RQℓ hRQℓ RGℓ hRGℓ gR hgR hzero rdℓ hrdℓ hO a).legs)
      (fun a => (physKindG T R F PΦ C O RQℓ hRQℓ RGℓ hRGℓ gR hgR hzero rdℓ hrdℓ hO a).idx)
      (fun a => (physKindG T R F PΦ C O RQℓ hRQℓ RGℓ hRGℓ gR hgR hzero rdℓ hrdℓ hO a).Ψ) := by
  have hRdA := physHRd_gauge T R F Pp gg gR hgR rdF tagTr lineR trXL Tf grOf tagged fam mult tagIx ptX H hrdA
  have hfX : ∀ (o : Bool) (z : List (Fin D)) (t : ℕ),
      readerFam PΦ PL (PFam z) ((PRo).letter (.odd o)) t =
        fun b c => listEndFib PΦ b c (rdF ((PRo).letter (.odd o)) (z.getD t 0) b c) := fun o z t =>
    funext fun b => funext fun c => phys_reader_fam T R F gR hgR PΦ rdF z _ t b c
  refine readerCondsL_of_tagsK PRo (physRoleOf T R) tagTr lineR trXL PΦ (physLetterT T R) R.L.complexEmbedding crd
    PPt PPt PFam (tagSwapU PRo (physRoleOf T R) lineR PΦ (physLetterT T R) PPt PPt PFam)
    (tagBlockU PRo (physRoleOf T R) tagTr PΦ (physLetterT T R) PPt PPt PFam) (fun _ _ => (0, 0)) frSh R.σ
    parS
    (cutFrM_B PRo tagTr lineR trXL Pp gg (physLetterT T R) Tf grOf tagged fam mult tagIx enc rowI colI blkX multX
      encA encE encX ιA H hinjA hinjX)
    (cutM_htotL PRo tagTr lineR trXL Pp gg (physLetterT T R) Tf grOf tagged fam mult tagIx enc rowI colI blkX multX
      encA encE encX ιA H hinjA hinjX)
    (fun _ _ _ _ _ => Iff.rfl) htrXL
    (cut_tag_coords_m PRo tagTr lineR trXL Pp gg (physLetterT T R) Tf grOf tagged fam mult tagIx enc rowI colI blkX
      multX encA encE encX ιA ptX H hinjA hinjX hptX) hRdA (fun o z t l c hc => ?_)
    (physFam_reader_tag T R F PΦ gR hgR rdF)
    (fun t a _ => physHΨ_gauge T R F Pp gg C O RQℓ hRQℓ RGℓ hRGℓ gR hgR hzero rdF rdℓ hrdℓ e fam tagIx ptX hO
      hcomp hPj hPgj t a) hCI
    (fun x t₀ h => compiledAtomsS_reader_sort PRo _ _ x t₀ h)
    (physReader_idx_lt T R F Pp gg C O RQℓ hRQℓ RGℓ hRGℓ gR hgR hzero rdℓ hrdℓ hO G)
    (fun v l => readerA_hkM PRo tagTr lineR trXL Pp gg (physLetterT T R) Tf grOf tagged fam mult tagIx enc rowI colI
      blkX multX liveI encA encE encX ιA ptX MR PFam crd hexM hinjA hinjX hR hliveA H hptXl hXc hRdA v l)
    (fun b v l => readerX_hkM PRo tagTr lineR trXL Pp gg (physLetterT T R) Tf grOf tagged fam mult tagIx enc rowI colI
      blkX multX liveI encA encE encX ιA PFam crd hexM hinjA hinjX H b
      (fun z t i r s => by
        rw [hfX b z t]
        exact cutRow_comm_readerKron PRo Pp gg (physLetterT T R) fam rowI colI blkX multX liveI ML hexM hinjA hinjX hL _
          (Or.inr ⟨b, rfl⟩) _ (fun i r s b' c => hrdXL b _ i r s b' c) i r s)
      (fun z t i r s => by
        rw [hfX b z t]
        exact cutCol_comm_readerKron PRo Pp gg (physLetterT T R) fam rowI colI blkX multX liveI MR hexM hinjA hinjX hR _
          (Or.inr ⟨b, rfl⟩) _ (fun i r s b' c => hrdXR b _ i r s b' c) i r s)
      (fun z t s s' h => by
        rw [hfX b z t] at h
        exact readerKron_listEndFib_live T R F Pp gg liveI _ _ (fun b' c i j => hrdXlive b _ b' c i j) s s' h)
      blkXv (fun z t s s' h => by
        rw [hfX b z t] at h
        exact readerKron_listEndFib_blk T R F Pp gg fam blkX multX _ _ _ (fun b' c i j => hrdXblk b _ b' c i j) s s'
          h) v l)
  show physFam T R F gR hgR PΦ rdF z (Fin.natAdd _ ((PRo).letter (.odd o)), readerRefs t) l c = 0
  unfold physFam
  rw [atomFamOf_reader]
  refine listCast_fam_apply_zero PΦ PL _ _ _ l c ?_
  show listEndFib PΦ l c (rdF _ (z.getD t 0) l c) = 0
  rw [hrdX o _ l c hc]
  simp only [listEndFib, Matrix.mul_zero, Matrix.zero_mul]

include hexM hinjA hinjX hL hR hliveA in
/-- **The conditions of the plain atoms of the physical record tables at the cut with matrix
indices** (Lemma 17.27): the letters read off the blocks of the tags with the unions of the plain
roles of the tags, on the frames at
the cut with matrix indices, with the strand parities `parS`, at the configured data `physKindG`,
when the reader projectors are the projectors of the gauge (`hPj`, `hPgj`), the families of the readers of the sort
letters other than a typed `X` are the gauged families of their tags (`hrdA`), the projectors of a typed `X` step the
labels by their tags (`hptX`), keep the labels (`hptXl`) and commute with the units of the slots (`hXr`, `hXc`), the
grade controlled projectors satisfy the law of the controlled projectors at the collected blocks (`hBlk`), the coupon
maps of the collected blocks carry the units of their input to their output `A` (`hU`), the partner tags of `A` are an
involution (`hιA`), the tag indices of `A` are injective (`htagIx`) and the coefficients are field elements (`hCI`);
the positions of the code legs are below the number of tags (`physRole_idx_lt`). -/
theorem physPlainCondsL_gaugeM [Fintype Gl] (hO : OpsLiteral C O)
    (hcomp : ∀ (x : Fin (physTables T R).letters) (v : Fin D) (b c : J₀),
      codeCompOf C ⟨rdℓ x, (hrdℓ x).mem⟩ b c (e v) = rdF x v b c)
    (hPj : ∀ {k : ℕ} (z : Fin k → Fin D), physPj T R F PΦ C RQℓ hRQℓ e z = ptAt PΦ PL PPt (List.ofFn z))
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
    (hrdA : ∀ (x : Fin (physTables T R).letters) (v : Fin D) (b c : J₀), IsSortT PRo x →
      (∀ o, (PRo).letter (.odd o) ≠ x) → rdF x v b c = gaugeRd gg (physLetterT T R) Tf tagIx x v b c)
    (hBlk : ∀ bw : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀,
      PhysLegLaw T R F O RGℓ gR ((PRo).coupon (.block bw)) 0 ((PRo).words bw).length)
    (Im : GateImpls Blk B Lf.period J₀) (upar : Blk → Fin B → ZMod 2)
    (parP : ∀ y (a b : J₀), Rg.Idx (.letter y) a b → ZMod 2) (lamL : LineLetter Lf.period → J₀ → ZMod 2)
    (hU : CouponUnitLaws T R F Pp gR hgR ML MR Im upar parP lamL)
    (hιA : ∀ v : Gy (PL ((PRo).letter .even)), ιA _ (ιA _ v) = v)
    (htagIx : Function.Injective (tagIx ((PRo).letter .even)))
    (hCI : CoefInclusion PRo (physRoleOf T R) PΦ PL R.L.complexEmbedding PPt PPt PFam)
    (frSh : Slot Lf.period (physTables T R).letters (physTables T R).signature.coupons → Config D → J₀ → ZMod 2)
    (parS : Fin sd → ZMod 2) (G : NonemptyConnectedPublicGraphInput) :
    PlainCondsL PRo (physRoleOf T R) tagTr lineR trXL crd
      (keyFrL R.L.complexEmbedding crd parS PK MFr MTup)
      (keyFrRL tagTr (trXv tagTr trXL) R.L.complexEmbedding crd PK MFr MTup) frSh
      (keyPlainML R.L.complexEmbedding crd parS PK MFr MTup) R.σ parS
      (κ := R.L.complexEmbedding) (e := e)
      {a | a ∈ compiledAtomsS PRo (stdConfig (PRo).words)
        (compiledGroupsOf Lf.toPeriodicLift.period_pos (PRo).words physCollect (physCode G))}
      (tagCount (compiledExprOf PRo Lf.toPeriodicLift.period_pos physCollect (physCode G))) MFr
      (fun a => (physKindG T R F PΦ C O RQℓ hRQℓ RGℓ hRGℓ gR hgR hzero rdℓ hrdℓ hO a).legs)
      (fun a => (physKindG T R F PΦ C O RQℓ hRQℓ RGℓ hRGℓ gR hgR hzero rdℓ hrdℓ hO a).idx)
      (fun a => (physKindG T R F PΦ C O RQℓ hRQℓ RGℓ hRGℓ gR hgR hzero rdℓ hrdℓ hO a).Ψ) (keyCL crd PK) := by
  have TC := cut_tag_coords_m PRo tagTr lineR trXL Pp gg (physLetterT T R) Tf grOf tagged fam mult tagIx enc rowI colI
    blkX multX encA encE encX ιA ptX H hinjA hinjX hptX
  have hPgl := gaugePt_labels PRo Pp gg (physLetterT T R) fam tagIx ptX hptXl
  have hPgR := cutRow_comm_gaugePt PRo Pp gg (physLetterT T R) fam tagIx rowI colI blkX multX liveI ptX hexM hinjA
    hinjX hXr
  have hPgC := cutCol_comm_gaugePt PRo Pp gg (physLetterT T R) fam tagIx rowI colI blkX multX liveI ptX hexM hinjA
    hinjX hXc
  have hRdA := physHRd_gauge T R F Pp gg gR hgR rdF tagTr lineR trXL Tf grOf tagged fam mult tagIx ptX H hrdA
  have hcomm : ∀ (z : List (Fin D)) (bw : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀),
      FamComm PRo PΦ PL (ptAt PΦ PL PPt z) (PFam z) (.block bw) := fun z w => by
    have h := phys_blk_f T R F PΦ C O RGℓ hRGℓ e gR hgR rdF hO hzero hBlk z.get w
    rw [List.ofFn_get] at h
    refine famComm_block_congr_even PRo PΦ PL _ _ (fun t => ?_) _ w h
    rw [hPgj z.get t, List.ofFn_get]
  have hιinj : ∀ f f' : Gy (PL ((PRo).letter .even)), ιA _ f = ιA _ f' → f = f' := fun f f' h => by
    rw [← hιA f, h, hιA f']
  have hFL : ∀ (bw : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀) (z : List (Fin D)) (r : TagRefs) (a c : J₀) (i : Blk)
      (p q : Fin B),
      shapeAt PΦ PL (gUnits gg (physLetterT T R) ML i p q)
          ((withReaders PSig).output (Fin.castAdd _ ((PRo).coupon (.block bw)))) ((PRo).words bw).length a c *
          PFam z (Fin.castAdd _ ((PRo).coupon (.block bw)), r) a c =
        PFam z (Fin.castAdd _ ((PRo).coupon (.block bw)), r) a c *
          shapeAt PΦ PL (gUnits gg (physLetterT T R) ML i p q)
            ((withReaders PSig).input (Fin.castAdd _ ((PRo).coupon (.block bw)))) 0 a c :=
    fun bw z r a c i p q => FCm (fun x => ML (PL x) i p q) (fun x => ML (PL x) i p q) _ 0 (.block bw)
      z r a c (fun h => (hU.block bw h a c i p q).1)
  have hFR : ∀ (bw : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀) (z : List (Fin D)) (r : TagRefs) (a c : J₀) (i : Blk)
      (p q : Fin B),
      shapeAt PΦ PL (gUnits gg (physLetterT T R) MR i p q)
          ((withReaders PSig).output (Fin.castAdd _ ((PRo).coupon (.block bw)))) ((PRo).words bw).length a c *
          PFam z (Fin.castAdd _ ((PRo).coupon (.block bw)), r) a c =
        PFam z (Fin.castAdd _ ((PRo).coupon (.block bw)), r) a c *
          shapeAt PΦ PL (gUnits gg (physLetterT T R) MR i p q)
            ((withReaders PSig).input (Fin.castAdd _ ((PRo).coupon (.block bw)))) 0 a c :=
    fun bw z r a c i p q => FCm (fun x => MR (PL x) i p q) (fun x => MR (PL x) i p q) _ 0 (.block bw)
      z r a c (fun h => (hU.block bw h a c i p q).2)
  exact plainCondsL_of_tagsG PRo (physRoleOf T R) tagTr lineR PΦ (physLetterT T R) PPt PPt PFam trXL
    R.L.complexEmbedding crd (fun _ => ((0 : Fin n), (0 : Fin n))) frSh R.σ parS
    (physRoles_roleOf_coupon T R)
    (cutFrM_B PRo tagTr lineR trXL Pp gg (physLetterT T R) Tf grOf tagged fam mult tagIx enc rowI colI blkX multX
      encA encE encX ιA H hinjA hinjX)
    (cutM_htotL PRo tagTr lineR trXL Pp gg (physLetterT T R) Tf grOf tagged fam mult tagIx enc rowI colI blkX multX
      encA encE encX ιA H hinjA hinjX)
    (fun _ _ _ _ _ => Iff.rfl)
    (fun t a _ => physHΨ_gauge T R F Pp gg C O RQℓ hRQℓ RGℓ hRGℓ gR hgR hzero rdF rdℓ hrdℓ e fam tagIx ptX hO
      hcomp hPj hPgj t a)
    (physFam_coupon_free T R F PΦ gR hgR rdF) hCI H.lines TC
    (cutM_hlineTup PRo Pp gg (physLetterT T R) fam mult enc rowI colI blkX multX encA encE encX ιA) hRdA
    (fun _ => rfl)
    (fun v v' s h h' => gaugePt_disj PRo Pp gg (physLetterT T R) fam tagIx ptX htagIx v v' s h h')
    (cutM_hAstr0 PRo Pp gg (physLetterT T R) fam mult tagIx enc rowI colI blkX multX encA encE encX ιA ptX) hcomm
    (fun w v l c o i h => couponBlk_ioM PRo (physRoleOf T R) tagTr lineR trXL Pp gg (physLetterT T R) Tf grOf tagged
      fam mult tagIx enc rowI colI blkX multX liveI encA encE encX ιA ptX crd hexM hinjA hinjX hliveA H hptX ML MR PFam
      hL hR hptXl hXr hXc PPt hPgl hPgR hPgC (physRoles_roleOf_coupon T R) (physFam_coupon_free T R F PΦ gR hgR rdF)
      hcomm (fun _ => rfl) w (hFL w) (hFR w) v l c o i h)
    (fun w refs t l => block_hkeyM PRo (physRoleOf T R) tagTr lineR trXL Pp gg (physLetterT T R) Tf grOf tagged fam
      mult tagIx enc rowI colI blkX multX liveI encA encE encX ιA ptX crd hexM hinjA hinjX hliveA H hptX ML MR PFam hL
      hR hptXl hXr hXc PPt hPgl hPgR hPgC (physRoles_roleOf_coupon T R) (physFam_coupon_free T R F PΦ gR hgR rdF) hcomm
      (fun _ => rfl) R.L.complexEmbedding parS hRdA hιinj w (hFL w) (hFR w) refs t l)
    (fun k refs _ h => physRole_idx_lt T R F Pp gg C O RQℓ hRQℓ RGℓ hRGℓ gR hgR hzero rdℓ hrdℓ hO G k refs h)

end PhysCondsM

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
