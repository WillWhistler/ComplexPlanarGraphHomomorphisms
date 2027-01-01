module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQGaugeX
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQFibre
public import SymPlGH.Evaluation.Ordinary.Record.Q.QRoleBitLaws
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QCoordsGauge
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The odd generators on the letters at the cut

Section 17 (Clifford summands), Lemma 17.27 (a pure cup has entry `[J(a) = rev c]`).

On `A` the right multiplication by the odd generator is the left one (`cutOddRA_eq`): the cup of `A` slides the left
multiplication to the transposed right one (`bend_slide_outer`) and, by the cup conjunct of the generator, to the
transposed left one, and the cup is unitary. So the left and right odd generators of the bit laws at the cut
(`oddGenL`, `oddGenR` on the carriers `qCarrier`) are, letter by letter, the left multiplication on `A` for both, the
left and right multiplications on the typed `X` and its dual, and the identity on the other letters (`cutGen_A`,
`cutGen_X`, `cutGen_other`): the letter data of a coherent matrix-unit gauge of type Q.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity)
open PlanarCounting.Statement SymPlGH.GHStatement
open Matrix
open scoped Matrix Kronecker

namespace Ribbon

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq
attribute [local instance] CutRecordCore.fJ CutRecordCore.dJ CutRecordCore.fGy CutRecordCore.dGy
attribute [local instance] CutRecordCore.gG CutRecordCore.fG CutRecordCore.dG CutRecordCore.aG
attribute [local instance] CutRecordCore.fBlk CutRecordCore.dBlk CutRecordCore.nB CutRecordCore.nD

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0}
  [NeZero Lf.period] {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀} (I : CutRecordCore T)
  {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
  (hc : RoleParity (physRoleOf T R ((physRoles T R).coupon .copy)))
  (hw₁ : cutSigIn T R .copy = [(physRoles T R).letter .even])
  (hw₂ : cutSigOut T R .copy = [(physRoles T R).letter .even, (physRoles T R).letter .even])
  (u : ∀ a : I.J₀, I.Rg.Idx (.letter (cutL .even)) a a → ℂ)
  (hs : ∀ o, RoleParity (physRoleOf T R ((physRoles T R).coupon (.split o))))
  (hs₁ : ∀ o, cutSigIn T R (.split o) = [(physRoles T R).letter (.odd o)])
  (hs₂ : ∀ o, cutSigOut T R (.split o) = [(physRoles T R).letter (.odd o), (physRoles T R).letter .even])
  (hcu : ∀ o, RoleParity (physRoleOf T R ((physRoles T R).coupon (.cup o))))
  (hca : ∀ o, RoleParity (physRoleOf T R ((physRoles T R).coupon (.cap (!o)))))
  (h₁ : ∀ o, cutSigIn T R (.cup o) = [(physRoles T R).letter .even])
  (h₂ : ∀ o, cutSigOut T R (.cup o) = [(physRoles T R).letter (.odd o), (physRoles T R).letter (.odd (!o))])
  (h₃ : ∀ o, cutSigIn T R (.cap (!o)) = [(physRoles T R).letter (.odd (!o)), (physRoles T R).letter (.odd o)])
  (h₄ : ∀ o, cutSigOut T R (.cap (!o)) = [])

open scoped Notation.PD

/-- The left odd generator of the bit laws at the cut. -/
abbrev cutQL : LetterOps (Rg := I.Rg) := oddGenL (· ∈ qCarrier) (qActL PD) u

/-- The right odd generator of the bit laws at the cut. -/
abbrev cutQR : LetterOps (Rg := I.Rg) := oddGenR (· ∈ qCarrier) (qActR PD) u

/-- **The odd generators of the bit laws at the cut on an odd letter**: the left and right multiplications. -/
theorem cutGen_X (o : Bool) (l m : I.J₀) :
    cond false (cutQR I u) (cutQL I u) (cutL (.odd o)) () 0 0 l m = cutOddLX I R u hcu hca h₁ h₂ h₃ h₄ o l m ∧
      cond true (cutQR I u) (cutQL I u) (cutL (.odd o)) () 0 0 l m = cutOddRX I R u o (hs o) (hs₁ o) (hs₂ o) l m := by
  have hmem : (cutL (.odd o) : PLetter Lf.period) ∈ qCarrier := by
    cases o
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hPL := I.q_cut_palette_laws
  constructor
  · show (if cutL (.odd o) ∈ qCarrier then I.Rg.leftMulMat (qActL PD (cutL (.odd o))) (u l) m else 1) = _
    rw [ite_eq_left hmem, qActL_odd, hPL.actLX_eq R o (hcu o) (hca o) (h₁ o) (h₂ o) (h₃ o) (h₄ o)]
    rfl
  · show (if cutL (.odd o) ∈ qCarrier then I.Rg.rightMulMat (qActR PD (cutL (.odd o))) (u m) l else 1) = _
    rw [ite_eq_left hmem, qActR_odd, hPL.actRX_eq R o (hs o) (hs₁ o) (hs₂ o)]
    rfl

/-- **The odd generators of the bit laws at the cut off the carriers** are the identity. -/
theorem cutGen_other (Q : Bool) (y : PLetter Lf.period) (hy : y ∉ qCarrier) (l m : I.J₀) :
    cond Q (cutQR I u) (cutQL I u) y () 0 0 l m = 1 := by
  cases Q
  · exact ite_eq_right hy
  · exact ite_eq_right hy

open Classical in
/-- **The grading of the letters at the cut for the parity of the bit**: the grading on the carriers of the odd
generator, the identity on the other letters. -/
def cutQPar (y : PLetter Lf.period) (l m : I.J₀) : Matrix (I.Rg.Idx (.letter y) l m) (I.Rg.Idx (.letter y) l m) ℂ :=
  if y ∈ qCarrier then SymPlGH.Algebra.Super.gradingOp (I.par (.letter y) l m) else 1

/-- The parity operator of the strand at the cut is its grading operator. -/
theorem cutQPar_A (l m : I.J₀) :
    cutQPar I (cutL .even) l m = SymPlGH.Algebra.Super.gradingOp (I.par (.letter (cutL .even)) l m) :=
  ite_eq_left (Finset.mem_insert_self _ _)

/-- The parity operator of an odd letter at the cut is its grading operator. -/
theorem cutQPar_X (o : Bool) (l m : I.J₀) :
    cutQPar I (cutL (.odd o)) l m = SymPlGH.Algebra.Super.gradingOp (I.par (.letter (cutL (.odd o))) l m) := by
  refine ite_eq_left ?_
  cases o
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

/-- The parity operator of a letter outside the carrier is the identity. -/
theorem cutQPar_other (y : PLetter Lf.period) (hy : y ∉ qCarrier) (l m : I.J₀) : cutQPar I y l m = 1 :=
  ite_eq_right hy

omit [NeZero Lf.period] in
/-- The carriers of the odd generator are the letters of type Q of the tables. -/
theorem not_mem_qCarrier {y : PLetter Lf.period}
    (hy : ¬ CutGaugeQ.IsQY (ρ := physRoles T R) (σ' := physLetterT T R) y) : y ∉ qCarrier := by
  intro h
  apply hy
  simp only [qCarrier, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
