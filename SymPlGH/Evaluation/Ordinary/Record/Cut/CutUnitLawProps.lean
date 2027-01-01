module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutRecordInputs

/-!
# The unit laws of the coupon maps at the cut

See Lemma 17.27 and Section 17.

For left and right units `mL`, `mR` on the fibres of the letters of a regular fibre of the palette of the assembly at
the cut, the laws of the coupon maps at refined tags at the units of their letters, one for each role, and the law of
the pure bends: at every pair of strands joined by the routing of a role the fibre of the coupon map carries the
units, the same unit between two rows or two columns, and the bends carry the units of their first leg to the
transposed units of their second. These are the fields `hmCopy` … `hmBend` of the inputs of the records assembly at
the cut (`CutRecordCore`), stated as propositions on the fibre and the units.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry LabelProp Strand CodeLegs
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity)
open Matrix
open scoped Matrix Kronecker

namespace Ribbon

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  {pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀} (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {line neutral evenSort : PLetter Lf.period → Prop}
  {reader : ∀ W : Word (PLetter Lf.period), Set (Mat (cutPalB pd).dim W W)} {Rg : RegularFibre (cutPalB pd) J₀}
  (Pp : PlainPalette Rg line neutral evenSort reader) {Blk : Type} {B : ℕ}
  (mL mR : ∀ y : PLetter Lf.period, Blk → Fin B → Fin B → ∀ a b : J₀,
    Matrix (Rg.Idx (.letter y) a b) (Rg.Idx (.letter y) a b) ℂ)

/-- **The unit law of the role Copy** (`hmCopy`; Section 17): the copy carries the left unit of its input to its first
output, the right unit to its second output, and balances the right unit of its first output with the left unit of its
second. -/
def UnitLawCopy : Prop :=
  ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
      (h : RoleParity (physRoleOf T R ((physRoles T R).coupon .copy))) i p q (a c : J₀),
      cutShape T R Pp mL (cutSigOut T R .copy) 0 i p q a c * cutRoleF T R Pp .copy h a c =
          cutRoleF T R Pp .copy h a c * cutShape T R Pp mL (cutSigIn T R .copy) 0 i p q a c ∧
        cutShape T R Pp mR (cutSigOut T R .copy) 1 i p q a c * cutRoleF T R Pp .copy h a c =
          cutRoleF T R Pp .copy h a c * cutShape T R Pp mR (cutSigIn T R .copy) 0 i p q a c ∧
        cutShape T R Pp mR (cutSigOut T R .copy) 0 i p q a c * cutRoleF T R Pp .copy h a c =
          cutShape T R Pp mL (cutSigOut T R .copy) 1 i p q a c * cutRoleF T R Pp .copy h a c

/-- **The unit law of the role Counit** (`hmCounit`; Section 17): the counit sees the left and the right unit of its
input alike. -/
def UnitLawCounit : Prop :=
  ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
      (h : RoleParity (physRoleOf T R ((physRoles T R).coupon .counit))) i p q (a c : J₀),
      cutRoleF T R Pp .counit h a c * cutShape T R Pp mL (cutSigIn T R .counit) 0 i p q a c =
          cutRoleF T R Pp .counit h a c * cutShape T R Pp mR (cutSigIn T R .counit) 0 i p q a c

/-- **The unit law of the role Root** (`hmRoot`; Section 17): the root emits the left and the right unit of its output
alike. -/
def UnitLawRoot : Prop :=
  ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
      (h : RoleParity (physRoleOf T R ((physRoles T R).coupon .root))) i p q (a c : J₀),
      cutShape T R Pp mL (cutSigOut T R .root) 0 i p q a c * cutRoleF T R Pp .root h a c =
          cutShape T R Pp mR (cutSigOut T R .root) 0 i p q a c * cutRoleF T R Pp .root h a c

/-- **The unit law of the role Split** (`hmSplit`; Section 17): the split carries the left unit of the odd input to its
odd output, the right unit to its output `A`, and balances the right unit of its odd output with the left unit of its
output `A`. -/
def UnitLawSplit : Prop :=
  ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (o : Bool)
      (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.split o)))) i p q (a c : J₀),
      cutShape T R Pp mL (cutSigOut T R (.split o)) 0 i p q a c * cutRoleF T R Pp (.split o) h a c =
          cutRoleF T R Pp (.split o) h a c * cutShape T R Pp mL (cutSigIn T R (.split o)) 0 i p q a c ∧
        cutShape T R Pp mR (cutSigOut T R (.split o)) 1 i p q a c * cutRoleF T R Pp (.split o) h a c =
          cutRoleF T R Pp (.split o) h a c * cutShape T R Pp mR (cutSigIn T R (.split o)) 0 i p q a c ∧
        cutShape T R Pp mR (cutSigOut T R (.split o)) 0 i p q a c * cutRoleF T R Pp (.split o) h a c =
          cutShape T R Pp mL (cutSigOut T R (.split o)) 1 i p q a c * cutRoleF T R Pp (.split o) h a c

/-- **The unit law of the role Cup** (`hmCup`; Section 17): the cup carries the left unit of `A` to its first output,
the right unit to its second output, and balances the right unit of its first output with the left unit of its second.
-/
def UnitLawCup : Prop :=
  ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (o : Bool)
      (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.cup o)))) i p q (a c : J₀),
      cutShape T R Pp mL (cutSigOut T R (.cup o)) 0 i p q a c * cutRoleF T R Pp (.cup o) h a c =
          cutRoleF T R Pp (.cup o) h a c * cutShape T R Pp mL (cutSigIn T R (.cup o)) 0 i p q a c ∧
        cutShape T R Pp mR (cutSigOut T R (.cup o)) 1 i p q a c * cutRoleF T R Pp (.cup o) h a c =
          cutRoleF T R Pp (.cup o) h a c * cutShape T R Pp mR (cutSigIn T R (.cup o)) 0 i p q a c ∧
        cutShape T R Pp mR (cutSigOut T R (.cup o)) 0 i p q a c * cutRoleF T R Pp (.cup o) h a c =
          cutShape T R Pp mL (cutSigOut T R (.cup o)) 1 i p q a c * cutRoleF T R Pp (.cup o) h a c

/-- **The unit law of the role Cap** (`hmCap`; Section 17): the cap balances the right unit of its first input with the
left unit of its second, and the left unit of its first input with the right unit of its second. -/
def UnitLawCap : Prop :=
  ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (o : Bool)
      (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.cap o)))) i p q (a c : J₀),
      cutRoleF T R Pp (.cap o) h a c * cutShape T R Pp mR (cutSigIn T R (.cap o)) 0 i p q a c =
          cutRoleF T R Pp (.cap o) h a c * cutShape T R Pp mL (cutSigIn T R (.cap o)) 1 i p q a c ∧
        cutRoleF T R Pp (.cap o) h a c * cutShape T R Pp mL (cutSigIn T R (.cap o)) 0 i p q a c =
          cutRoleF T R Pp (.cap o) h a c * cutShape T R Pp mR (cutSigIn T R (.cap o)) 1 i p q a c

/-- **The unit law of the role Block** (`hmBlock`; Section 17): the collected block carries the units of its input `A`
to its output `A` past the lines it creates. -/
def UnitLawBlock : Prop :=
  ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
      (w : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.block w)))) i p q (a c : J₀),
      cutShape T R Pp mL (cutSigOut T R (.block w)) ((physRoles T R).words w).length i p q a c *
        cutRoleF T R Pp (.block w) h a c =
          cutRoleF T R Pp (.block w) h a c * cutShape T R Pp mL (cutSigIn T R (.block w)) 0 i p q a c ∧
        cutShape T R Pp mR (cutSigOut T R (.block w)) ((physRoles T R).words w).length i p q a c *
          cutRoleF T R Pp (.block w) h a c =
          cutRoleF T R Pp (.block w) h a c * cutShape T R Pp mR (cutSigIn T R (.block w)) 0 i p q a c

/-- **The unit law of the role Bend** (`hmBend`; Section 17): the pure bends of `A`, `X` and its dual carry the units of
their first leg to the transposed units of their second (Lemma 17.27: a pure cup has entry `[J(a) = rev c]`), at every
record field. -/
def UnitLawBend : Prop :=
  ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (x : CompiledLetter Lf.period),
      ActsOn x →
      ∀ i p q (l m : J₀),
      mL (someL (physLetterT T R) ((physRoles T R).letter (CompiledLetter.dualL x))) i p q l m *
          cupKB (physRoles T R) Pp.fibre (physLetterT T R) (cutLB T R) x l m =
          cupKB (physRoles T R) Pp.fibre (physLetterT T R) (cutLB T R) x l m *
            (mR (someL (physLetterT T R) ((physRoles T R).letter x)) i p q m l)ᵀ ∧
        mR (someL (physLetterT T R) ((physRoles T R).letter (CompiledLetter.dualL x))) i p q l m *
          cupKB (physRoles T R) Pp.fibre (physLetterT T R) (cutLB T R) x l m =
          cupKB (physRoles T R) Pp.fibre (physLetterT T R) (cutLB T R) x l m *
            (mL (someL (physLetterT T R) ((physRoles T R).letter x)) i p q m l)ᵀ

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
