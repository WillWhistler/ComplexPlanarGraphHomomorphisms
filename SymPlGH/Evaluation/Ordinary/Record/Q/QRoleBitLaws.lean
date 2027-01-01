module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutUnitLawProps
public import SymPlGH.Evaluation.Ordinary.FermionPairOdd

/-!
# The bit laws of the coupon maps at a record of type Q

For type Q the same calculation is first done on the even matrix units, left and right multiplication by the two
odd generators being commuting odd involutions $l, r$ (Lemma 17.27); the tensor structure of the fermionic fibre
carries no Koszul sign (Lemma 17.16).

At a record of type Q the odd generator of the neutral blocks multiplies the fibres of the letters on the left and on
the right (`oddGenL`, `oddGenR`: through the left and right actions of the strand on the letters carrying matrix
units, the identity on the other letters). The **bit laws** of the coupon maps (`RoleBitLaws`) are the unit laws of
`CutUnitLawProps` with the odd generators in place of the matrix units, a single unit of one block: on the fibre over
the pairs the tensor structure carries no Koszul sign, so the module identities of the roles give these laws with no
sign. Where a generator passes a line or an edge it is transported (Section 17, one sign per graded block; the edge
carries the left generator to a phase times the right one through the super anti-isomorphism). So
the laws of the roles passing lines carry twisted
generators: `qLs ℓ`, `qRs ℓ` past one line `ℓ`, `qLB w` past the lines created by a block `w`, and `qLE o`, `qRE o`
at the edge (`BitLawEvenField`, `BitLawOddField`, `BitLawOddLeaf`, `BitLawExch`, `BitLawBlock`, `BitLawEdge`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity)
open SymPlGH.Evaluation.Odd.Record SymPlGH.Geometry
open Matrix

namespace Ribbon

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  {pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀} (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {line neutral evenSort : PLetter Lf.period → Prop}
  {reader : ∀ W : Word (PLetter Lf.period), Set (Mat (cutPalB pd).dim W W)} {Rg : RegularFibre (cutPalB pd) J₀}
  (Pp : PlainPalette Rg line neutral evenSort reader)

/-- The strand letter. -/
abbrev qStrandL : PLetter Lf.period := cutL .even

/-- **The left multiplication by the odd generator** on the letters carrying matrix units: through the left action
`actL y` of the strand on the letter, by the odd generator `u` at the left label; the identity on the other letters. -/
def oddGenL (carrier : PLetter Lf.period → Prop) [DecidablePred carrier]
    (actL : ∀ y : PLetter Lf.period, (cutPalB pd).homSpan (.tensor (.letter qStrandL) (.letter y)) (.letter y))
    (u : ∀ a : J₀, Rg.Idx (.letter qStrandL) a a → ℂ) (y : PLetter Lf.period) :
    Unit → Fin 1 → Fin 1 → ∀ a b : J₀, Matrix (Rg.Idx (.letter y) a b) (Rg.Idx (.letter y) a b) ℂ :=
  fun _ _ _ a b => if carrier y then Rg.leftMulMat (actL y) (u a) b else 1

/-- **The right multiplication by the odd generator** on the letters carrying matrix units: through the right action
`actR y` of the strand on the letter, by the odd generator `u` at the right label; the identity on the other
letters. -/
def oddGenR (carrier : PLetter Lf.period → Prop) [DecidablePred carrier]
    (actR : ∀ y : PLetter Lf.period, (cutPalB pd).homSpan (.tensor (.letter y) (.letter qStrandL)) (.letter y))
    (u : ∀ a : J₀, Rg.Idx (.letter qStrandL) a a → ℂ) (y : PLetter Lf.period) :
    Unit → Fin 1 → Fin 1 → ∀ a b : J₀, Matrix (Rg.Idx (.letter y) a b) (Rg.Idx (.letter y) a b) ℂ :=
  fun _ _ _ a b => if carrier y then Rg.rightMulMat (actR y) (u b) a else 1

/-- The type of an operator family on the letters as a single unit. -/
abbrev LetterOps : Type :=
  ∀ y : PLetter Lf.period, Unit → Fin 1 → Fin 1 → ∀ a b : J₀, Matrix (Rg.Idx (.letter y) a b) (Rg.Idx (.letter y) a b) ℂ

variable (qL qR : LetterOps (Rg := Rg)) (qLs qRs : LineLetter Lf.period → LetterOps (Rg := Rg))
  (qLB : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀ → LetterOps (Rg := Rg)) (qLE qRE : Bool → LetterOps (Rg := Rg))
  (qG : LetterOps (Rg := Rg))

/-- **The bit law of the edge** (Lemma 17.20): the edge carries the right generator of its input, after the grading
`qG` of the input, to the twisted left generator `qLE o` of its output, and the left generator of its input, after the
grading, to the twisted right generator `qRE o` of its output. -/
def BitLawEdge : Prop :=
  ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (o : Bool)
      (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.edge o)))) (a c : J₀),
      cutShape T R Pp (qLE o) (cutSigOut T R (.edge o)) 0 () 0 0 a c * cutRoleF T R Pp (.edge o) h a c =
        cutRoleF T R Pp (.edge o) h a c *
          cutShape T R Pp (fun y i p q a b => qR y i p q a b * qG y i p q a b) (cutSigIn T R (.edge o)) 0 () 0 0 a c ∧
      cutShape T R Pp (qRE o) (cutSigOut T R (.edge o)) 0 () 0 0 a c * cutRoleF T R Pp (.edge o) h a c =
        cutRoleF T R Pp (.edge o) h a c *
          cutShape T R Pp (fun y i p q a b => qL y i p q a b * qG y i p q a b) (cutSigIn T R (.edge o)) 0 () 0 0 a c

/-- **The bit law of the even field** (Section 17): the even field carries the left generator of its input `A`
past the line to the generator twisted by the line at its output, and the right generator, which passes no line, to
its output. -/
def BitLawEvenField : Prop :=
  ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (r : Fin Lf.period)
      (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.evenField r)))) (a c : J₀),
      cutShape T R Pp (qLs (r, false)) (cutSigOut T R (.evenField r)) 0 () 0 0 a c *
          cutRoleF T R Pp (.evenField r) h a c =
        cutRoleF T R Pp (.evenField r) h a c * cutShape T R Pp qL (cutSigIn T R (.evenField r)) 1 () 0 0 a c ∧
      cutShape T R Pp qR (cutSigOut T R (.evenField r)) 0 () 0 0 a c * cutRoleF T R Pp (.evenField r) h a c =
        cutRoleF T R Pp (.evenField r) h a c * cutShape T R Pp qR (cutSigIn T R (.evenField r)) 1 () 0 0 a c

/-- **The bit law of the odd field** (Section 17): the odd field carries the left generator of its input `A`
past the line to the generator twisted by the line, and the right generator, which passes no line, to its odd
output. -/
def BitLawOddField : Prop :=
  ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (r : Fin Lf.period) (o : Bool)
      (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.oddField r o)))) (a c : J₀),
      cutShape T R Pp (qLs (r, !o)) (cutSigOut T R (.oddField r o)) 0 () 0 0 a c *
          cutRoleF T R Pp (.oddField r o) h a c =
        cutRoleF T R Pp (.oddField r o) h a c * cutShape T R Pp qL (cutSigIn T R (.oddField r o)) 1 () 0 0 a c ∧
      cutShape T R Pp qR (cutSigOut T R (.oddField r o)) 0 () 0 0 a c * cutRoleF T R Pp (.oddField r o) h a c =
        cutRoleF T R Pp (.oddField r o) h a c * cutShape T R Pp qR (cutSigIn T R (.oddField r o)) 1 () 0 0 a c

/-- **The bit law of the odd leaf** (Section 17): the odd leaf sees the left generator of its odd input as the
right one twisted by the line. -/
def BitLawOddLeaf : Prop :=
  ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (r : Fin Lf.period) (o : Bool)
      (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.oddLeaf r o)))) (a c : J₀),
      cutRoleF T R Pp (.oddLeaf r o) h a c * cutShape T R Pp qL (cutSigIn T R (.oddLeaf r o)) 1 () 0 0 a c =
        cutRoleF T R Pp (.oddLeaf r o) h a c * cutShape T R Pp (qRs (r, o)) (cutSigIn T R (.oddLeaf r o)) 1 () 0 0 a c

/-- **The bit law of the exchange** (Section 17): the exchange carries the left generator of its odd input past
its input line, and the right generator past its output line, to the generators twisted by the line at its odd
output. -/
def BitLawExch : Prop :=
  ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (ℓ : LineLetter Lf.period) (o : Bool)
      (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.exch ℓ o)))) (a c : J₀),
      cutShape T R Pp (qLs ℓ) (cutSigOut T R (.exch ℓ o)) 0 () 0 0 a c * cutRoleF T R Pp (.exch ℓ o) h a c =
        cutRoleF T R Pp (.exch ℓ o) h a c * cutShape T R Pp qL (cutSigIn T R (.exch ℓ o)) 1 () 0 0 a c ∧
      cutShape T R Pp (qRs ℓ) (cutSigOut T R (.exch ℓ o)) 0 () 0 0 a c * cutRoleF T R Pp (.exch ℓ o) h a c =
        cutRoleF T R Pp (.exch ℓ o) h a c * cutShape T R Pp qR (cutSigIn T R (.exch ℓ o)) 1 () 0 0 a c

/-- **The bit law of the block** (Section 17): the collected block carries the left generator of its input `A`
past the lines it creates to the twisted generator `qLB w` at its output `A`, and the right generator, which passes
no line, to its output `A`. -/
def BitLawBlock : Prop :=
  ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
      (w : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.block w)))) (a c : J₀),
      cutShape T R Pp (qLB w) (cutSigOut T R (.block w)) ((physRoles T R).words w).length () 0 0 a c *
          cutRoleF T R Pp (.block w) h a c =
        cutRoleF T R Pp (.block w) h a c * cutShape T R Pp qL (cutSigIn T R (.block w)) 0 () 0 0 a c ∧
      cutShape T R Pp qR (cutSigOut T R (.block w)) ((physRoles T R).words w).length () 0 0 a c *
          cutRoleF T R Pp (.block w) h a c =
        cutRoleF T R Pp (.block w) h a c * cutShape T R Pp qR (cutSigIn T R (.block w)) 0 () 0 0 a c

/-- **The bit laws of the coupon maps** (Section 17, Clifford summands): the unit laws of the roles and of the pure
bends with the odd generators `qL`, `qR` in place of the matrix units; the roles passing lines and the edge carry the
twisted generators `qLs`, `qRs`, `qLB`, `qLE`, `qRE`. -/
structure RoleBitLaws : Prop where
  copy : UnitLawCopy T Pp qL qR
  counit : UnitLawCounit T Pp qL qR
  root : UnitLawRoot T Pp qL qR
  split : UnitLawSplit T Pp qL qR
  cup : UnitLawCup T Pp qL qR
  cap : UnitLawCap T Pp qL qR
  edge : BitLawEdge T Pp qL qR qLE qRE qG
  evenField : BitLawEvenField T Pp qL qR qLs
  oddField : BitLawOddField T Pp qL qR qLs
  oddLeaf : BitLawOddLeaf T Pp qL qRs
  exch : BitLawExch T Pp qL qR qLs qRs
  block : BitLawBlock T Pp qL qR qLB
  bend : UnitLawBend T Pp qL qR

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
