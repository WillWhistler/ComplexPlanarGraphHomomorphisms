module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQOddGenR
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutPaletteB

/-!
# The components of the support controls commute with the odd generators at the cut

See Lemma 17.27.

On `A` the components of the support control are the tags (`CutRecordCore.h_rq_al`), which commute with the left and the
right multiplications by the odd involution of the unit grade, central on the neutral fibre (`cutOddL_comm_tag`,
`cutOddR_comm_tag`), and with the grading (`hTfPar`): `cutRQlA_comm`. On a typed `X` the components of the support
control are those of the controlled projector divided by its scale (`CutRecordCore.comp_RQl`), so they commute with the
left and right actions of the involution and with the grading when the components of the controlled projector do
(`cutRQlX_comm`). These are the block hypotheses of the commutation of the reader projectors with the generators
(`gLetterComm_physPj`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open scoped Matrix Kronecker

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural
open SymPlGH.Evaluation.Odd.Record LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity)
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Algebra.Super (gradingOp sgn)

namespace Ribbon

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq
attribute [local instance] CutRecordCore.fJ CutRecordCore.dJ CutRecordCore.fGy CutRecordCore.dGy
attribute [local instance] CutRecordCore.gG CutRecordCore.fG CutRecordCore.dG CutRecordCore.aG
attribute [local instance] CutRecordCore.fBlk CutRecordCore.dBlk

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0}
  [NeZero Lf.period] {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀} (I : CutRecordCore T)
  {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
  (hc : RoleParity (physRoleOf T R ((physRoles T R).coupon .copy)))
  (hr : RoleParity (physRoleOf T R ((physRoles T R).coupon .root)))
  (hw₁ : cutSigIn T R .copy = [(physRoles T R).letter .even])
  (hw₂ : cutSigOut T R .copy = [(physRoles T R).letter .even, (physRoles T R).letter .even])
  (hv₀ : cutSigIn T R .root = []) (hv₁ : cutSigOut T R .root = [(physRoles T R).letter .even])
  (u : ∀ a : I.J₀, I.Rg.Idx (.letter (cutL .even)) a a → ℂ)


include hr hv₀ hv₁ in
/-- **On `A` the components of the support control commute with the left and the right multiplications by the odd
involution, central on the neutral fibre, and with the grading.** -/
theorem cutRQlA_comm
    (hcen : ∀ a v, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ v = v →
      I.Rg.leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) (u a) a v =
        I.Rg.leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) v a (u a))
    (hgr : ∀ a, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ u a = u a) (v : Fin I.D) (l m : I.J₀) :
    codeCompOf I.C ⟨I.toCutPalData.RQl (compiledLetterIdx Lf.period .even), I.toCutPalData.RQl_memB _⟩ l m (I.e v) *
        cutOddL I R hc hw₁ hw₂ u l m =
      cutOddL I R hc hw₁ hw₂ u l m *
        codeCompOf I.C ⟨I.toCutPalData.RQl (compiledLetterIdx Lf.period .even), I.toCutPalData.RQl_memB _⟩ l m
          (I.e v) ∧
    codeCompOf I.C ⟨I.toCutPalData.RQl (compiledLetterIdx Lf.period .even), I.toCutPalData.RQl_memB _⟩ l m (I.e v) *
        cutOddR I R hc hw₁ hw₂ u l m =
      cutOddR I R hc hw₁ hw₂ u l m *
        codeCompOf I.C ⟨I.toCutPalData.RQl (compiledLetterIdx Lf.period .even), I.toCutPalData.RQl_memB _⟩ l m
          (I.e v) ∧
    codeCompOf I.C ⟨I.toCutPalData.RQl (compiledLetterIdx Lf.period .even), I.toCutPalData.RQl_memB _⟩ l m (I.e v) *
        gradingOp (I.par (.letter (cutL .even)) l m) =
      gradingOp (I.par (.letter (cutL .even)) l m) *
        codeCompOf I.C ⟨I.toCutPalData.RQl (compiledLetterIdx Lf.period .even), I.toCutPalData.RQl_memB _⟩ l m
          (I.e v) := by
  rw [I.h_rq_al v l m]
  exact ⟨(cutOddL_comm_tag I R hc hr hw₁ hw₂ hv₀ hv₁ u hcen hgr _ l m).symm,
    (cutOddR_comm_tag I R hc hr hw₁ hw₂ hv₀ hv₁ u hcen hgr _ l m).symm, I.hTfPar _ l m⟩

/-- **The commutation of the components of the controlled projector of a typed `X` with the actions of the odd
generator and with the grading** at a record field: the left action by `u l` on `X(l, m)`, the right action by `u m`
and the grading. -/
def CutRQXComm (o : Bool) (hcu : RoleParity (physRoleOf T R ((physRoles T R).coupon (.cup o))))
    (hca : RoleParity (physRoleOf T R ((physRoles T R).coupon (.cap (!o)))))
    (h₁ : cutSigIn T R (.cup o) = [(physRoles T R).letter .even])
    (h₂ : cutSigOut T R (.cup o) = [(physRoles T R).letter (.odd o), (physRoles T R).letter (.odd (!o))])
    (h₃ : cutSigIn T R (.cap (!o)) = [(physRoles T R).letter (.odd (!o)), (physRoles T R).letter (.odd o)])
    (h₄ : cutSigOut T R (.cap (!o)) = [])
    (hs : RoleParity (physRoleOf T R ((physRoles T R).coupon (.split o))))
    (hs₁ : cutSigIn T R (.split o) = [(physRoles T R).letter (.odd o)])
    (hs₂ : cutSigOut T R (.split o) = [(physRoles T R).letter (.odd o), (physRoles T R).letter .even]) : Prop :=
  ∀ (v : Fin I.D) (l m : I.J₀),
    codeCompOf I.C ⟨I.RQ (compiledLetterIdx Lf.period (.odd o)), I.toCutPalData.RQ_memB _⟩ l m (I.e v) *
        I.Rg.leftMulMat (cutActLXG I.toCutPalData T R o hcu hca h₁ h₂ h₃ h₄) (u l) m =
      I.Rg.leftMulMat (cutActLXG I.toCutPalData T R o hcu hca h₁ h₂ h₃ h₄) (u l) m *
        codeCompOf I.C ⟨I.RQ (compiledLetterIdx Lf.period (.odd o)), I.toCutPalData.RQ_memB _⟩ l m (I.e v) ∧
    codeCompOf I.C ⟨I.RQ (compiledLetterIdx Lf.period (.odd o)), I.toCutPalData.RQ_memB _⟩ l m (I.e v) *
        I.Rg.rightMulMat (cutActRXG I.toCutPalData T R o hs hs₁ hs₂) (u m) l =
      I.Rg.rightMulMat (cutActRXG I.toCutPalData T R o hs hs₁ hs₂) (u m) l *
        codeCompOf I.C ⟨I.RQ (compiledLetterIdx Lf.period (.odd o)), I.toCutPalData.RQ_memB _⟩ l m (I.e v) ∧
    codeCompOf I.C ⟨I.RQ (compiledLetterIdx Lf.period (.odd o)), I.toCutPalData.RQ_memB _⟩ l m (I.e v) *
        gradingOp (I.par (.letter (cutL (.odd o))) l m) =
      gradingOp (I.par (.letter (cutL (.odd o))) l m) *
        codeCompOf I.C ⟨I.RQ (compiledLetterIdx Lf.period (.odd o)), I.toCutPalData.RQ_memB _⟩ l m (I.e v)

/-- **On a typed `X` the components of the support control commute with the actions of the odd generator and with
the grading** when those of the controlled projector do. -/
theorem cutRQlX_comm (o : Bool) (hcu : RoleParity (physRoleOf T R ((physRoles T R).coupon (.cup o))))
    (hca : RoleParity (physRoleOf T R ((physRoles T R).coupon (.cap (!o)))))
    (h₁ : cutSigIn T R (.cup o) = [(physRoles T R).letter .even])
    (h₂ : cutSigOut T R (.cup o) = [(physRoles T R).letter (.odd o), (physRoles T R).letter (.odd (!o))])
    (h₃ : cutSigIn T R (.cap (!o)) = [(physRoles T R).letter (.odd (!o)), (physRoles T R).letter (.odd o)])
    (h₄ : cutSigOut T R (.cap (!o)) = [])
    (hs : RoleParity (physRoleOf T R ((physRoles T R).coupon (.split o))))
    (hs₁ : cutSigIn T R (.split o) = [(physRoles T R).letter (.odd o)])
    (hs₂ : cutSigOut T R (.split o) = [(physRoles T R).letter (.odd o), (physRoles T R).letter .even])
    (hX : CutRQXComm I R u o hcu hca h₁ h₂ h₃ h₄ hs hs₁ hs₂) (v : Fin I.D) (l m : I.J₀) :
    codeCompOf I.C ⟨I.toCutPalData.RQl (compiledLetterIdx Lf.period (.odd o)), I.toCutPalData.RQl_memB _⟩ l m
          (I.e v) * I.Rg.leftMulMat (cutActLXG I.toCutPalData T R o hcu hca h₁ h₂ h₃ h₄) (u l) m =
      I.Rg.leftMulMat (cutActLXG I.toCutPalData T R o hcu hca h₁ h₂ h₃ h₄) (u l) m *
        codeCompOf I.C ⟨I.toCutPalData.RQl (compiledLetterIdx Lf.period (.odd o)), I.toCutPalData.RQl_memB _⟩ l m
          (I.e v) ∧
    codeCompOf I.C ⟨I.toCutPalData.RQl (compiledLetterIdx Lf.period (.odd o)), I.toCutPalData.RQl_memB _⟩ l m
          (I.e v) * I.Rg.rightMulMat (cutActRXG I.toCutPalData T R o hs hs₁ hs₂) (u m) l =
      I.Rg.rightMulMat (cutActRXG I.toCutPalData T R o hs hs₁ hs₂) (u m) l *
        codeCompOf I.C ⟨I.toCutPalData.RQl (compiledLetterIdx Lf.period (.odd o)), I.toCutPalData.RQl_memB _⟩ l m
          (I.e v) ∧
    codeCompOf I.C ⟨I.toCutPalData.RQl (compiledLetterIdx Lf.period (.odd o)), I.toCutPalData.RQl_memB _⟩ l m
          (I.e v) * gradingOp (I.par (.letter (cutL (.odd o))) l m) =
      gradingOp (I.par (.letter (cutL (.odd o))) l m) *
        codeCompOf I.C ⟨I.toCutPalData.RQl (compiledLetterIdx Lf.period (.odd o)), I.toCutPalData.RQl_memB _⟩ l m
          (I.e v) := by
  obtain ⟨h1, h2, h3⟩ := hX v l m
  simp only [I.comp_RQl, Matrix.smul_mul, Matrix.mul_smul, h1, h2, h3, and_self]

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
