module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQGaugeGens
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQRoleBits
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The odd generators of the bit laws at the type-Q cut are the multiplications of the gauge

See Section 17.

At the odd generator `CutRecordInputs.qU` the left and right odd generators of the bit laws (`cutQL`, `cutQR`) are,
letter by letter, the left and right multiplications by the generator on `A` (`cutQ_hHAL`, `cutQ_hHAR`), the left and
right multiplications on the typed `X` and its dual (`cutQ_hHX`) and the identity on the letters outside the carriers
(`cutQ_hHo`): the letter data of the coherent matrix-unit gauge of type Q at the cut.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity)
open PlanarCounting.Statement SymPlGH.GHStatement
open Matrix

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
  [NeZero Lf.period] {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀} (I : CutRecordInputs T) (hμ : I.μ = 2)
  {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

open scoped Notation.QL_QR

/-- **The left odd generator on `A` is the left multiplication by the generator.** -/
theorem cutQ_hHAL (l m : I.J₀) :
    cond false (QR) (QL) (cutL .even) () 0 0 l m =
      I.Rg.leftMulMat (cutMulG I.toCutPalData T R (cutRole_parity T R .copy trivial) (cutSigIn_copy T R)
        (cutSigOut_copy T R)) (I.qU hμ l) m := by
  have hmem : (cutL .even : PLetter Lf.period) ∈ qCarrier := Finset.mem_insert_self _ _
  show (if cutL .even ∈ qCarrier then I.Rg.leftMulMat (qActL I.toCutPalData (cutL .even)) (I.qU hμ l) m else 1) = _
  rw [ite_eq_left hmem, qActL_even,
    I.q_cut_palette_laws.mulF_eq R (cutRole_parity T R .copy trivial) (cutSigIn_copy T R) (cutSigOut_copy T R)]
  rfl

/-- **The right odd generator on `A` is the right multiplication by the generator.** -/
theorem cutQ_hHAR (l m : I.J₀) :
    cond true (QR) (QL) (cutL .even) () 0 0 l m =
      I.Rg.rightMulMat (cutMulG I.toCutPalData T R (cutRole_parity T R .copy trivial) (cutSigIn_copy T R)
        (cutSigOut_copy T R)) (I.qU hμ m) l := by
  have hmem : (cutL .even : PLetter Lf.period) ∈ qCarrier := Finset.mem_insert_self _ _
  show (if cutL .even ∈ qCarrier then I.Rg.rightMulMat (qActR I.toCutPalData (cutL .even)) (I.qU hμ m) l else 1) = _
  rw [ite_eq_left hmem, qActR_even,
    I.q_cut_palette_laws.mulF_eq R (cutRole_parity T R .copy trivial) (cutSigIn_copy T R) (cutSigOut_copy T R)]
  rfl

/-- **The odd generators on the typed `X` and its dual are the left and right multiplications.** -/
theorem cutQ_hHX (b : Bool) (l m : I.J₀) :
    cond false (QR) (QL) (cutL (.odd b)) () 0 0 l m =
        I.Rg.leftMulMat (cutActLXG I.toCutPalData T R b (cutRole_parity T R (.cup b) trivial)
          (cutRole_parity T R (.cap (!b)) trivial) (cutSigIn_cup T R b) (cutSigOut_cup T R b)
          (cutSigIn_cap_not T R b) (cutSigOut_cap T R (!b))) (I.qU hμ l) m ∧
      cond true (QR) (QL) (cutL (.odd b)) () 0 0 l m =
        I.Rg.rightMulMat (cutActRXG I.toCutPalData T R b (cutRole_parity T R (.split b) trivial)
          (cutSigIn_split T R b) (cutSigOut_split T R b)) (I.qU hμ m) l :=
  cutGen_X I.toCutRecordCore R (I.qU hμ) (fun o => cutRole_parity T R (.split o) trivial) (cutSigIn_split T R)
    (cutSigOut_split T R) (fun o => cutRole_parity T R (.cup o) trivial)
    (fun o => cutRole_parity T R (.cap (!o)) trivial) (cutSigIn_cup T R) (cutSigOut_cup T R) (cutSigIn_cap_not T R)
    (fun o => cutSigOut_cap T R (!o)) b l m

/-- **The odd generators off the letters of type Q are the identity.** -/
theorem cutQ_hHo (Q : Bool) (y : PLetter Lf.period)
    (hy : ¬ CutGaugeQ.IsQY (ρ := physRoles T R) (σ' := physLetterT T R) y) (l m : I.J₀) :
    cond Q (QR) (QL) y () 0 0 l m = 1 :=
  cutGen_other I.toCutRecordCore (I.qU hμ) Q y (not_mem_qCarrier R hy) l m

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
