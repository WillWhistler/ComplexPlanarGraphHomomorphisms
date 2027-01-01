module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQSplitPhaseC
public import SymPlGH.Evaluation.Ordinary.Record.PhysGradeLegs
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The fibre family of the cut as a configured family

On $A$ the physical grade and the two neutral even-centre readers are used, and at a fixed fibre label the
projectors are $P_g,L_i,R_j$, at the blocks of type Q (Lemma 17.27).

The fibre family of the configured data at the points of the tags of the gauged fibre at the cut, with the controlled
projectors `RQℓ` as the grade controlled projectors, is the family configured by the reader projectors of a family of
tag projectors `Pt` from the fibre family of the atoms (`physKFam_eq_cfgFam`), when the reader projectors of the
controlled projectors are those of `Pt` at the tags (`hPj`). This is the form in which the sectors of the nonzero bit
blocks are read off the configurations.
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

section CutQSplitCfg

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

open scoped Notation.PΦ SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PL_q Notation.PRo Notation.PEx
  SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PFam

variable (LB : LetterBends PRo F (physLetterT T R))
  {Gl : Type} [CommGroup Gl] [DecidableEq Gl] (tagTr : Fin D → Gl) [MulAction Gl J₀]
  (lineR : LineLetter Lf.period → Equiv.Perm J₀)

attribute [local instance] CutQCoords.dec CutQCoords.grp CutQCoords.deq CutQCoords.nz

variable {LB} (C : CutQCoords T R F Pp gg LB (D := D))

open scoped Notation.PSig_2 SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PFL

/-- **The fibre family of the cut is the configured family of the tag projectors** (Lemma 17.27): the reader
projectors of the controlled projectors at the tags being those of the tag projectors `Pt` (`hPj`), and the readers
of the code fibre the reads `rdF` (`hcomp`). -/
theorem physKFam_eq_cfgFam
    (rdF : ∀ x : Fin (physTables T R).letters, Fin D → ∀ b c : J₀,
      Matrix ((PΦ).Idx (.letter (PL x)) b c) ((PΦ).Idx (.letter (PL x)) b c) ℂ)
    (hcomp : ∀ (x : Fin (physTables T R).letters) (v : Fin D) (b c : J₀),
      codeCompOf (CodeFibre.gauge Pp gg C₀) ⟨RQ x, (h_rq x).mem⟩ b c (e v) = rdF x v b c)
    (Pt : ∀ x : Fin (physTables T R).letters, Fin D → Matrix (Fin (pdim PΦ PL x)) (Fin (pdim PΦ PL x)) ℂ)
    (hPj : ∀ {k : ℕ} (z : Fin k → Fin D),
      physPj T R F PΦ (CodeFibre.gauge Pp gg C₀) RQℓ hRQℓ e z = ptAt PΦ PL Pt (List.ofFn z))
    (G : NonemptyConnectedPublicGraphInput) (t : Fin (tagCount (PEx G)) → Fin D) :
    (PFam G t) = kronFam PΦ PL (inp := fun a : RefAtom PSig => (PSig).input a.1)
      (out := fun a : RefAtom PSig => (PSig).output a.1)
      (cfgFamily PRo (physRoleOf T R) PΦ PL (ptAt PΦ PL Pt (List.ofFn t)) (ptAt PΦ PL Pt (List.ofFn t))
        (physFam T R F gR hgR PΦ rdF (List.ofFn t))) := by
  unfold physKFam
  congr 1
  funext a
  rw [phys_h_leg_g T R F PΦ (CodeFibre.gauge Pp gg C₀) O RQℓ hRQℓ RQℓ hRQℓ gR hgR hzero rdF RQ h_rq hO.gauge e hcomp t a,
    hPj]

end CutQSplitCfg

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
