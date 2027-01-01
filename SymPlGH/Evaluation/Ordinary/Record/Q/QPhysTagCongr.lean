module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QPhysParity
public import SymPlGH.Evaluation.Ordinary.Record.Q.QPhysTagReads
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The family of the configured data reads the tags through the references

Lemma 17.27 (the readers at the tags of the
references).

The family of the configured data of the physical record tables at the points of the tags, in Kronecker coordinates,
agrees at two atoms of one coupon or reader whose references have one configuration (`physKron_congr_refConfig`, the
hypothesis `hΨc` of the bit split), and at two tuples of tags agreeing at the positions of the references of a labelled
atom (`physKron_congr_refPos`, the hypothesis `hΨp`).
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

section TagCongr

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
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {Dp : ℕ} (C : CodeFibre Φ Dp)
  (O : CodeOps F)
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
  (hO : OpsLiteral C O) {D : ℕ} [NeZero D] (e : Fin D ≃ Fin Dp) (lineR : LineLetter Lf.period → Equiv.Perm J₀)

open scoped SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PL Notation.PSig_2 Notation.PRo Notation.PKs

set_option hygiene false in
local notation "RdF" =>
  (fun (x : Fin (physTables T R).letters) (v : Fin D) (b c : J₀) => codeCompOf C ⟨RQ x, (h_rq x).mem⟩ b c (e v))

open scoped Notation.PKron

include hzero in
/-- **The family of the configured data at two atoms of one coupon or reader whose references have one configuration
agree** (the hypothesis `hΨc` of the bit split). -/
theorem physKron_congr_refConfig {kt : ℕ} (t : Fin kt → Fin D) (c : Fin (PSig).coupons) (r r' : TagRefs)
    (h : refConfig (List.ofFn t, List.ofFn t) r = refConfig (List.ofFn t, List.ofFn t) r') :
    (PKron t) (c, r) = (PKron t) (c, r') := by
  have hr := refTagsAgree_of_refConfig t r r' h
  have e := ((physKindG_Ψ_physPj T R F Φ C O RQℓ hRQℓ RQ h_rq gR hgR hzero hO e t (c, r)).trans
    (cfgFamily_physPj_congr T R F Φ C RQℓ hRQℓ e t t _ _ c r r' hr
      (physFam_congr T R F gR hgR hzero Φ RdF t t c r r' hr))).trans
    (physKindG_Ψ_physPj T R F Φ C O RQℓ hRQℓ RQ h_rq gR hgR hzero hO e t (c, r')).symm
  funext b d
  exact congrArg (fun M => kronAt Φ PL ((PSig).output c) b d * M b d * (kronAt Φ PL ((PSig).input c) b d)ᴴ) e

include hzero in
/-- **The family of the configured data at two tuples of tags agreeing at the positions of the references of a labelled
atom agree there** (the hypothesis `hΨp` of the bit split). -/
theorem physKron_congr_refPos {nC kt : ℕ} (z z' : Fin kt → Fin D) (a : RefAtomL PSig nC)
    (h : ∀ p ∈ refPos a, (List.ofFn z).getD p 0 = (List.ofFn z').getD p 0) :
    (PKron z) (forgetL a) = (PKron z') (forgetL a) := by
  have hr := refTagsAgree_of_refPos z z' a.2.1 h
  have e := ((physKindG_Ψ_physPj T R F Φ C O RQℓ hRQℓ RQ h_rq gR hgR hzero hO e z (forgetL a)).trans
    (cfgFamily_physPj_congr T R F Φ C RQℓ hRQℓ e z z' _ _ a.1 a.2.1 a.2.1 hr
      (physFam_congr T R F gR hgR hzero Φ RdF z z' a.1 a.2.1 a.2.1 hr))).trans
    (physKindG_Ψ_physPj T R F Φ C O RQℓ hRQℓ RQ h_rq gR hgR hzero hO e z' (forgetL a)).symm
  funext b d
  exact congrArg (fun M => kronAt Φ PL ((PSig).output (forgetL a).1) b d * M b d *
    (kronAt Φ PL ((PSig).input (forgetL a).1) b d)ᴴ) e

end TagCongr

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
