module

public import SymPlGH.Evaluation.Ordinary.Record.PhysReaderLegs
public import SymPlGH.Evaluation.Ordinary.Record.Strands.PlainFamComm
public import SymPlGH.Evaluation.Ordinary.Record.Strands.GaugeTags

/-!
# The plain roles of the physical record tables commute with the reader projectors

See Lemmas 17.27, 17.9 and 17.8.

A swap of two lines has no sort port. A collected block commutes with the reader projectors of its sort ports on the
fibre blocks of the atoms when its family does at every pair of outer labels (`hBlkF`, through
`plainComm_of_famComm`); so every plain role commutes with the reader projectors on its sort wire (`phys_hcomm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry LabelProp Strand CodeLegs
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Evaluation.Ordinary.Palette (PaletteData PLetter letterWordL rL lineExtAlph RoleParity)
open SymPlGH.OrderedCoordinateMatrix Matrix
open scoped Matrix Kronecker

namespace Ribbon

section Comm

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0}
  (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable (F : Alphabet (PLetter Lf.period))

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {line neutral evenSort : PLetter Lf.period → Prop}
  {reader : ∀ W : Word (PLetter Lf.period), Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {Dp : ℕ} (C : CodeFibre Φ Dp)
  (RQℓ : ∀ x : Fin (physTables T R).letters, Mat F.dim (.letter (someL (physLetterT T R) x))
    (.tensor codeLetter (.letter (someL (physLetterT T R) x))))
  (hRQℓ : ∀ x, RReal (F := F) (RQℓ x))
  {D : ℕ} [NeZero D] (e : Fin D ≃ Fin Dp)

variable (gR : ∀ c : Fin (physTables T R).signature.coupons, RoleParity (physRoleOf T R c) →
    Mat F.dim (ofList (someL (physLetterT T R)) ((physTables T R).signature.input c))
      (ofList (someL (physLetterT T R)) ((physTables T R).signature.output c)))
  (hgR : ∀ c h, RReal (F := F) (gR c h))
  (rdF : ∀ x : Fin (physTables T R).letters, Fin D → ∀ b c : J₀,
    Matrix (Φ.Idx (.letter (someL (physLetterT T R) x)) b c) (Φ.Idx (.letter (someL (physLetterT T R) x)) b c) ℂ)

/-- **Every plain role of the physical record tables commutes with the reader projectors on its sort wire**, when the
families of the collected blocks commute with the reader projectors of their sort ports at every pair of outer labels;
a swap of two lines has no sort port. -/
theorem phys_hcomm
    (hBlkF : ∀ {k : ℕ} (z : Fin k → Fin D) (bw : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀),
      FamComm (physRoles T R) Φ (someL (physLetterT T R)) (physPj T R F Φ C RQℓ hRQℓ e z)
        (physFam T R F gR hgR Φ rdF (List.ofFn z)) (.block bw))
    {k : ℕ} (z : Fin k → Fin D) (r : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀))
    (hr : isPlain r = true) :
    PlainComm (physRoles T R) (physPj T R F Φ C RQℓ hRQℓ e z)
      (fibreBlkΨ Φ (someL (physLetterT T R)) (physFam T R F gR hgR Φ rdF (List.ofFn z))) r := by
  rcases plain_cases r hr with ⟨ℓ, ℓ', rfl⟩ | ⟨bw, rfl⟩
  · intro inR tt p q _ _
    rw [show portReaders (W := PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)
        (CompiledRole.swap (N := Lf.period) ℓ ℓ').input = [] from rfl,
      show portReaders (W := PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)
        ((CompiledRole.swap (N := Lf.period) ℓ ℓ').output (physRoles T R).words) = [] from rfl]
    show _ * posOp _ 1 = posOp _ 1 * _
    rw [posOp_one, posOp_one, Matrix.mul_one, Matrix.one_mul]
  · exact plainComm_of_famComm (physRoles T R) Φ _ _ _ (phys_h_pl T R F Φ C RQℓ hRQℓ e z) _ (hBlkF z bw)

end Comm

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
