module

public import SymPlGH.Evaluation.Ordinary.Record.PhysGaugeConds
public import SymPlGH.Evaluation.Ordinary.Record.PhysMatrixUnits
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation
public import SymPlGH.Evaluation.Ordinary.Record.Notation

/-!
# The physical premises of the tables at the cut, type Q

See Lemma 17.27.

When the reader projectors of the controlled projectors are projectors `Pt` of the tags (`hPj`) and so are those of
the grade controlled projectors on `A` (`hPgj`), the fibre family of the configured data at the points of the tags is
the family configured by `Pt` (`physHΨ_pt`: the hypothesis `hΨ` of the tables at the cut, at every atom). The fibre
family of a coupon carries an operator at a position in the gauge when the coupon map carries it before the gauge
(`physFam_comm_gauge`, `physFam_out_gauge`); with the operators the units of the letters, these are the hypotheses
`hF…` of the tables at the cut.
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
open scoped Matrix Kronecker

namespace Ribbon

section PhysPrem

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
  {Dp : ℕ} (C : CodeFibre (Pp.gauge gg).fibre Dp) (O : CodeOps F)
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

open scoped Notation.PΦ SymPlGH.Evaluation.Ordinary.TypedRecord.Notation.PFam

/-- **The fibre family of the configured data at the points of the tags is the family configured by projectors `Pt`
of the tags**, when the reader projectors of the controlled projectors are `Pt` (`hPj`) and so are those of the grade
controlled projectors on `A` (`hPgj`). -/
theorem physHΨ_pt (hO : OpsLiteral C O)
    (hcomp : ∀ (x : Fin (physTables T R).letters) (v : Fin D) (b c : J₀),
      codeCompOf C ⟨rdℓ x, (hrdℓ x).mem⟩ b c (e v) = rdF x v b c)
    (Pt : ∀ x : Fin (physTables T R).letters, Fin D → Matrix (Fin (pdim PΦ (someL (physLetterT T R)) x))
      (Fin (pdim PΦ (someL (physLetterT T R)) x)) ℂ)
    (hPj : ∀ {k : ℕ} (z : Fin k → Fin D), physPj T R F PΦ C RQℓ hRQℓ e z = ptAt PΦ (someL (physLetterT T R)) Pt
      (List.ofFn z))
    (hPgj : ∀ {k : ℕ} (z : Fin k → Fin D) (t : ℕ),
      physPj T R F PΦ C RGℓ hRGℓ e z ((physRoles T R).letter .even) t =
        ptAt PΦ (someL (physLetterT T R)) Pt (List.ofFn z) ((physRoles T R).letter .even) t)
    {kt : ℕ} (t : Fin kt → Fin D) (a : RefAtom (withReaders (physTables T R).signature)) :
    (physKindG T R F PΦ C O RQℓ hRQℓ RGℓ hRGℓ gR hgR hzero rdℓ hrdℓ hO a).Ψ
        (tagPointAt (CompiledLetter Lf.period) e t
          (physKindG T R F PΦ C O RQℓ hRQℓ RGℓ hRGℓ gR hgR hzero rdℓ hrdℓ hO a).idx) =
      cfgFamily (physRoles T R) (physRoleOf T R) PΦ (someL (physLetterT T R))
        (ptAt PΦ (someL (physLetterT T R)) Pt (List.ofFn t)) (ptAt PΦ (someL (physLetterT T R)) Pt (List.ofFn t))
        (PFam (List.ofFn t)) a := by
  rw [phys_h_leg_g T R F PΦ C O RQℓ hRQℓ RGℓ hRGℓ gR hgR hzero rdF rdℓ hrdℓ hO e hcomp t a, hPj,
    cfgFamily_congr_even (physRoles T R) (physRoleOf T R) PΦ (someL (physLetterT T R)) _ _ _
      (physRoles_coupon_roleOf T R) (hPgj t)]

end PhysPrem

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
