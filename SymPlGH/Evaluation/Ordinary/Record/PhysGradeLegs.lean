module

public import SymPlGH.Evaluation.Ordinary.Record.PhysReaderLegs
public import SymPlGH.Evaluation.Ordinary.Record.Strands.ConfiguredLegsGrade

/-!
# The configured data with code legs of the physical record tables with grade controlled projectors

On $A$ the physical grade and the two neutral even-centre readers are used, and at a fixed fibre label the
projectors are $P_g,L_i,R_j$ (Lemma 17.27): the tags of the record are grade and centre data.

Over a palette `F` on the letters of the state palette (`PhysReaderLegs`), every letter of the physical record tables
carries a controlled projector of its tags `RQℓ x` and a grade controlled projector `RGℓ x`, whose component at the
opened point of a tag is the grade projector of its transition. The configured data with code legs of the atoms
(`physKindG`, from `cfgKindG`) read the guarded roles other than the counit between the controlled projectors of
their ports and the counit and the plain roles with the grade controlled projectors of their sort inputs; their fibre
family at the points of the tags is the family configured by the two families of reader projectors from the fibre
family of the atoms (`phys_h_leg_g`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry LabelProp Strand CodeLegs
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity)
open SymPlGH.OrderedCoordinateMatrix Matrix
open scoped Matrix Kronecker

namespace Ribbon

section Legs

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
  (O : CodeOps F)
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
  {D : ℕ} (rdF : ∀ x : Fin (physTables T R).letters, Fin D → ∀ b c : J₀,
    Matrix (Φ.Idx (.letter (someL (physLetterT T R) x)) b c) (Φ.Idx (.letter (someL (physLetterT T R) x)) b c) ℂ)
  (rdℓ : ∀ x : Fin (physTables T R).letters, Mat F.dim (.letter (someL (physLetterT T R) x))
    (.tensor codeLetter (.letter (someL (physLetterT T R) x))))
  (hrdℓ : ∀ x, RReal (F := F) (rdℓ x))

/-- **The configured data with code legs of the atoms of the physical record tables with grade controlled
projectors** (`cfgKindG`): as `physKind`, with the coupons of the counit and of the plain roles configured by the
grade controlled projectors `RGℓ` of their sort inputs. -/
def physKindG (hO : OpsLiteral C O) (a : RefAtom (withReaders (physTables T R).signature)) :
    LegKind Φ C (physLetterT T R) a :=
  cfgKindG (physRoles T R) (physRoleOf T R) Φ C (physLetterT T R) (physRq T R F O RQℓ) (phys_hrq T R F O RQℓ hRQℓ)
    (physQc T R F Φ C RQℓ hRQℓ) (phys_h_qc T R F Φ C O RQℓ hRQℓ hO) (physRq T R F O RGℓ) (phys_hrq T R F O RGℓ hRGℓ)
    (physQc T R F Φ C RGℓ hRGℓ) (phys_h_qc T R F Φ C O RGℓ hRGℓ hO) hO (physGC T R F gR)
    (phys_hg_c T R F gR hgR hzero)
    (readerAtomMap (physLetterT T R) fun y => listCodeMap (rdℓ y))
    (rReal_readerAtomMap (physLetterT T R) (fun y => listCodeMap (rdℓ y)) (fun y => rReal_listCodeMap (hrdℓ y))
      hzero)
    (fun a => passOfList O (physLetterT T R) ((withReaders (physTables T R).signature).output a.1))
    (fun _ => rReal_passOfList O (physLetterT T R) _)
    (fun _ => passage_passOfList hO (physLetterT T R) _) a

/-- **The fibre family of the configured data at the points of the tags is the family configured by the two
families of reader projectors** from the fibre family of the atoms: the reader projectors `physPj` of the controlled
projectors `RQℓ` at the guarded ports and those of the grade controlled projectors `RGℓ` at the inputs of the counit
and of the plain roles. -/
theorem phys_h_leg_g (hO : OpsLiteral C O) [NeZero D] (e : Fin D ≃ Fin Dp)
    (hcomp : ∀ (x : Fin (physTables T R).letters) (v : Fin D) (b c : J₀),
      codeCompOf C ⟨rdℓ x, (hrdℓ x).mem⟩ b c (e v) = rdF x v b c)
    {k : ℕ} (z : Fin k → Fin D) (a : RefAtom (withReaders (physTables T R).signature)) :
    (physKindG T R F Φ C O RQℓ hRQℓ RGℓ hRGℓ gR hgR hzero rdℓ hrdℓ hO a).Ψ
        (tagPointAt (CompiledLetter Lf.period) e z
          (physKindG T R F Φ C O RQℓ hRQℓ RGℓ hRGℓ gR hgR hzero rdℓ hrdℓ hO a).idx) =
      cfgFamily (physRoles T R) (physRoleOf T R) Φ (someL (physLetterT T R)) (physPj T R F Φ C RQℓ hRQℓ e z)
        (physPj T R F Φ C RGℓ hRGℓ e z) (physFam T R F gR hgR Φ rdF (List.ofFn z)) a :=
  cfgKindG_cfgFamily (physRoles T R) (physRoleOf T R) Φ C (physLetterT T R) (physRq T R F O RQℓ)
    (phys_hrq T R F O RQℓ hRQℓ) (physQc T R F Φ C RQℓ hRQℓ) (phys_h_qc T R F Φ C O RQℓ hRQℓ hO) (physRq T R F O RGℓ)
    (phys_hrq T R F O RGℓ hRGℓ) (physQc T R F Φ C RGℓ hRGℓ) (phys_h_qc T R F Φ C O RGℓ hRGℓ hO) hO (physGC T R F gR)
    (phys_hg_c T R F gR hgR hzero) (readerAtomMap (physLetterT T R) fun y => listCodeMap (rdℓ y))
    (rReal_readerAtomMap (physLetterT T R) (fun y => listCodeMap (rdℓ y)) (fun y => rReal_listCodeMap (hrdℓ y))
      hzero)
    (fun a => passOfList O (physLetterT T R) ((withReaders (physTables T R).signature).output a.1))
    (fun _ => rReal_passOfList O (physLetterT T R) _)
    (fun _ => passage_passOfList hO (physLetterT T R) _) e z (physPj T R F Φ C RQℓ hRQℓ e z)
    (physPj T R F Φ C RGℓ hRGℓ e z) (phys_h_pj T R F Φ C RQℓ hRQℓ e z) (phys_h_pj T R F Φ C RGℓ hRGℓ e z)
    (physRoles_coupon_roleOf T R) (physFam T R F gR hgR Φ rdF (List.ofFn z))
    (physFam_coupon T R F gR hgR Φ rdF hzero (List.ofFn z))
    (phys_hrdc T R F gR hgR Φ rdF hzero e rdℓ hrdℓ hcomp (List.ofFn z)) a

end Legs

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
