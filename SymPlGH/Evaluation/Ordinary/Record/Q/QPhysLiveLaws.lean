module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QLiveUnitLaws
public import SymPlGH.Evaluation.Ordinary.Record.PhysMatrixUnits
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation
public import SymPlGH.Evaluation.Ordinary.Record.Q.Notation
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The unit laws of the physical record tables of type Q on the matrix parts of the live coordinates

Section 17 (Lemma 17.20 for Clifford summands), Lemma 17.27 (Clifford summands).

When the fibres of the coupon map of a role carry the units of their letters at given positions (the fields of
`CouponUnitLaws`), the fibre family of the physical record tables at every atom of the coupon, in a coherent
matrix-unit gauge of type Q, restricted to the live coordinates and split into matrix parts and bits, carries the units
of the slots of the matrix parts beside the identity on the bits (`CutGaugeQ.physLive_comm`, `physLive_out`,
`physLive_in`; the side `false` reads the left units and the row slot, `true` the right units, the indices exchanged,
and the column slot). When the coupon map of an edge also commutes with the grading of the bits pulled back from the
gauge (on the typed `X` the grading of the gauge, `CutGaugeQ.gradFib_letterX`), the restriction carries the units beside
the parities of the bits on both sides (`CutGaugeQ.physLive_edge`).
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
open Matrix
open scoped Matrix Kronecker

namespace Ribbon

section PhysLive

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

open scoped Notation.PCoup Notation.PSig SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PL_q Notation.PRo
  Notation.LA

variable (F : Alphabet (PLetter Lf.period))
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {line neutral evenSort : PLetter Lf.period → Prop}
  {reader : ∀ W : Word (PLetter Lf.period), Set (Mat F.dim W W)}
  {Rg : RegularFibre F J₀} {Pp : PlainPalette Rg line neutral evenSort reader}
  (gR : ∀ c : Fin (physTables T R).signature.coupons, RoleParity (physRoleOf T R c) →
    Mat F.dim (ofList (someL (physLetterT T R)) ((physTables T R).signature.input c))
      (ofList (someL (physLetterT T R)) ((physTables T R).signature.output c)))
  (hgR : ∀ c h, RReal (F := F) (gR c h))
  (hzero : ∀ X Y : Word (PLetter Lf.period), RReal (F := F) (0 : Mat F.dim X Y))
  {D : ℕ} [NeZero D] (rdF : ∀ x : Fin (physTables T R).letters, Fin D → ∀ b c : J₀,
    Matrix (Rg.Idx (.letter (someL (physLetterT T R) x)) b c) (Rg.Idx (.letter (someL (physLetterT T R) x)) b c) ℂ)
  {LB : LetterBends PRo F (physLetterT T R)} {Blk : Type} [Fintype Blk] [DecidableEq Blk] [Nonempty Blk] {B : ℕ}
  [NeZero B]
  {ML MR : ∀ y : PLetter Lf.period, Blk → Fin B → Fin B → ∀ l m : J₀,
    Matrix (Rg.Idx (.letter y) l m) (Rg.Idx (.letter y) l m) ℂ}
  {G' : Type} [Fintype G'] [DecidableEq G']
  {TA : G' → ∀ l m : J₀, Matrix (Rg.Idx (.letter LA) l m) (Rg.Idx (.letter LA) l m) ℂ}
  {ιg : G' → G'} {blkOf : G' → Blk × Blk} {K : ℕ}
  {PX : ∀ (b : Bool) (l m : J₀), Matrix (Rg.Idx (.letter (letterX PRo (physLetterT T R) b)) l m)
    (Rg.Idx (.letter (letterX PRo (physLetterT T R) b)) l m) ℂ}
  {V : ∀ (y : PLetter Lf.period) (l m : J₀), Matrix (Rg.Idx (.letter y) l m) (Rg.Idx (.letter y) l m) ℂ}
  {famA : ∀ l m : J₀, Rg.Idx (.letter LA) l m → G'} {multA : ∀ l m : J₀, Rg.Idx (.letter LA) l m → Fin 2}
  {rowA colA : ∀ l m : J₀, Rg.Idx (.letter LA) l m → Fin B}
  {blkX : ∀ (b : Bool) (l m : J₀), Rg.Idx (.letter (letterX PRo (physLetterT T R) b)) l m → Blk × Blk}
  {rowX colX : ∀ (b : Bool) (l m : J₀), Rg.Idx (.letter (letterX PRo (physLetterT T R) b)) l m → Fin B}
  {multX : ∀ (b : Bool) (l m : J₀), Rg.Idx (.letter (letterX PRo (physLetterT T R) b)) l m → Fin K}
  {liveX : ∀ (b : Bool) (l m : J₀), Rg.Idx (.letter (letterX PRo (physLetterT T R) b)) l m → Bool}
  {πX : ∀ l m : J₀, Rg.Idx (.letter (letterX PRo (physLetterT T R) true)) l m ≃
    Rg.Idx (.letter (letterX PRo (physLetterT T R) false)) m l}
  {lA GrA : ∀ l m : J₀, Matrix (Rg.Idx (.letter LA) l m) (Rg.Idx (.letter LA) l m) ℂ}
  {lX rX GrX : ∀ (b : Bool) (l m : J₀), Matrix (Rg.Idx (.letter (letterX PRo (physLetterT T R) b)) l m)
    (Rg.Idx (.letter (letterX PRo (physLetterT T R) b)) l m) ℂ} {Mq : QMultCoords K}

open scoped Notation.GQ_GG_etc SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.QC

namespace CutGaugeQ

open Classical

variable (hQ : GQ) (hσ : Function.Injective (physLetterT T R)) (hlA2 : ∀ l m, lA l m * lA l m = 1)
  (hlX2 : ∀ b l m, lX b l m * lX b l m = PX b l m)
include hQ

end CutGaugeQ

end PhysLive

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
