module

public import SymPlGH.Evaluation.Ordinary.Record.PhysMatrixUnits
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QLiveUnitLaws
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation
public import SymPlGH.Evaluation.Ordinary.Record.Q.Notation

/-!
# The collected blocks of the physical family carry the units of type Q

Section 17 (a collected block carries the units of its input `A` to
its output `A` past the lines it creates), Lemma 17.27, Clifford summands.

When the coupon map of every collected block carries the left and the right units of its input `A` to those of its
output `A` (`hB`, the unit law of the role Block on the fibres), the fibre family of the atoms in a gauge carries the
units of type Q of the gauge (`CutGaugeQ.unitQ`) of the input of a collected block to those of its output
(`physFam_block_unitQ`): the hypothesis `hFu` of the collected blocks at the cut.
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

namespace Ribbon

section BlockUnitsQ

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
  (gR : ∀ c : Fin (physTables T R).signature.coupons, RoleParity (physRoleOf T R c) →
    Mat F.dim (ofList (someL (physLetterT T R)) ((physTables T R).signature.input c))
      (ofList (someL (physLetterT T R)) ((physTables T R).signature.output c)))
  (hgR : ∀ c h, RReal (F := F) (gR c h))
  (hzero : ∀ X Y : Word (PLetter Lf.period), RReal (F := F) (0 : Mat F.dim X Y))
  {D : ℕ} [NeZero D] (rdF : ∀ x : Fin (physTables T R).letters, Fin D → ∀ b c : J₀,
    Matrix ((Pp.gauge gg).fibre.Idx (.letter (someL (physLetterT T R) x)) b c)
      ((Pp.gauge gg).fibre.Idx (.letter (someL (physLetterT T R) x)) b c) ℂ)
  {Blk : Type} {B : ℕ}
  (ML MR : ∀ y : PLetter Lf.period, Blk → Fin B → Fin B → ∀ a b : J₀,
    Matrix (Rg.Idx (.letter y) a b) (Rg.Idx (.letter y) a b) ℂ)

open scoped Notation.PCoup Notation.PSig SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PL_q

include hzero in
/-- **The fibre family of a collected block in a gauge carries the units of type Q of its input `A` to those of its
output `A`** (the hypothesis `hFu` at the cut), when the coupon map of every collected block carries the left and the
right units of its input to those of its output (`hB`). -/
theorem physFam_block_unitQ
    (hB : ∀ (bw : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀) (h : RoleParity (physRoleOf T R (PCoup (.block bw))))
      (a c : J₀) (i : Blk) (p q : Fin B),
      shapeAt Pp.fibre PL (fun x => ML (PL x) i p q) ((PSig).output (PCoup (.block bw)))
          ((physRoles T R).words bw).length a c * Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c =
        Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c *
          shapeAt Pp.fibre PL (fun x => ML (PL x) i p q) ((PSig).input (PCoup (.block bw))) 0 a c ∧
      shapeAt Pp.fibre PL (fun x => MR (PL x) i p q) ((PSig).output (PCoup (.block bw)))
          ((physRoles T R).words bw).length a c * Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c =
        Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c *
          shapeAt Pp.fibre PL (fun x => MR (PL x) i p q) ((PSig).input (PCoup (.block bw))) 0 a c)
    (w : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀) (bo : Bool) (z : List (Fin D)) (l c : J₀) (i : Blk)
    (r s : Fin B) :
    shapeAt (Pp.gauge gg).fibre PL (CutGaugeQ.unitQ (σ' := physLetterT T R) (ML := ML) (MR := MR) gg bo i r s)
        ((withReaders PSig).output (Fin.castAdd (physTables T R).letters (PCoup (.block w))))
        ((physRoles T R).words w).length l c *
      physFam T R F gR hgR (Pp.gauge gg).fibre rdF z
        (Fin.castAdd (physTables T R).letters (PCoup (.block w)), refs₀) l c =
    physFam T R F gR hgR (Pp.gauge gg).fibre rdF z
        (Fin.castAdd (physTables T R).letters (PCoup (.block w)), refs₀) l c *
      shapeAt (Pp.gauge gg).fibre PL (CutGaugeQ.unitQ (σ' := physLetterT T R) (ML := ML) (MR := MR) gg bo i r s)
        ((withReaders PSig).input (Fin.castAdd (physTables T R).letters (PCoup (.block w)))) 0 l c := by
  cases bo
  · exact physFam_comm_gauge T R F Pp gg gR hgR hzero rdF (fun x => ML (PL x) i r s) (fun x => ML (PL x) i r s)
      _ 0 (.block w) z refs₀ l c (fun h => (hB w h l c i r s).1)
  · exact physFam_comm_gauge T R F Pp gg gR hgR hzero rdF (fun x => MR (PL x) i s r) (fun x => MR (PL x) i s r)
      _ 0 (.block w) z refs₀ l c (fun h => (hB w h l c i s r).2)

end BlockUnitsQ

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
