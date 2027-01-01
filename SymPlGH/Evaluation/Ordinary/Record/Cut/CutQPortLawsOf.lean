module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQSplitAt
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQParity
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QGaugeGensR
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The port laws of the atoms at the type-Q cut

See Section 17.

In a signed coherent matrix-unit gauge of type Q the letter operators of the odd generators `qL`, `qR` (`H Q y :=
cond Q qR qL y`) read through the letter columns are the generators in the gauge (`colBlocks_gaugeGens`, the hypothesis
`hcolG`) and keep the labels (`cutQ_hGl`); with the generators the left and right multiplications of the gauge on `A`
and the typed `X` and the identity elsewhere, they restrict on the live coordinates to the odd generators at the sector
`qSecQ + qSecA` (`CutGaugeQR.liveGensR`), the grading of the gauge being the parity operator of the carriers
(`cutQ_gaugePar`). So the port laws of the atoms at the cut follow from the unit laws, the commutation with the reader
projectors, the reader laws and the laws of the roles with a twisted generator (`cutQPortLaws_of`).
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
open SymPlGH.Algebra.Super (gradingOp)
open Matrix
open scoped Matrix Kronecker BigOperators

namespace Ribbon

section PortLaws

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0}
  [NeZero Lf.period] {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀} (I : CutRecordCore T)
  {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq
attribute [local instance] CutRecordCore.fJ CutRecordCore.dJ CutRecordCore.fGy CutRecordCore.dGy
attribute [local instance] CutRecordCore.gG CutRecordCore.fG CutRecordCore.dG CutRecordCore.aG
attribute [local instance] CutRecordCore.fBlk CutRecordCore.dBlk CutRecordCore.nB CutRecordCore.nD
attribute [local instance] CutQCoords.dec CutQCoords.grp CutQCoords.deq CutQCoords.nz

variable {K₀ : ℕ} [NeZero K₀]
  {V : ∀ (y : PLetter Lf.period) (l m : I.J₀), Matrix (I.Rg.Idx (.letter y) l m) (I.Rg.Idx (.letter y) l m) ℂ}
  {famA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → I.Gy (cutL .even)}
  {multA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → Fin 2}
  {rowA colA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → Fin I.B}
  {blkX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → I.Blk × I.Blk}
  {rowX colX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Fin I.B}
  {multX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Fin (2 * (2 * (2 * K₀)))}
  {liveX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Bool}
  {πX : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL (.odd true))) l m ≃ I.Rg.Idx (.letter (cutL (.odd false))) m l}
  {lA GrA : ∀ l m : I.J₀, Matrix (I.Rg.Idx (.letter (cutL .even)) l m) (I.Rg.Idx (.letter (cutL .even)) l m) ℂ}
  {lX rX GrX : ∀ (b : Bool) (l m : I.J₀), Matrix (I.Rg.Idx (.letter (cutL (.odd b))) l m)
    (I.Rg.Idx (.letter (cutL (.odd b))) l m) ℂ}

variable {rA : ∀ l m : I.J₀, Matrix (I.Rg.Idx (.letter (cutL .even)) l m) (I.Rg.Idx (.letter (cutL .even)) l m) ℂ}
  (hR : CutGaugeQR (physRoles T R) I.Pp (physLetterT T R) (cutLB T R) I.mL I.mR (I.Tf (cutL .even))
    (I.ιA (cutL .even)) I.blkOf (fun b l m => I.readProjL R (.odd b) l m) V famA multA rowA colA blkX rowX colX
    multX liveX πX lA GrA lX rX GrX (qMultStd K₀) rA)
  (hlA2 : ∀ l m, lA l m * lA l m = 1) (hlX2 : ∀ b l m, lX b l m * lX b l m = I.readProjL R (.odd b) l m)

variable {Dp : ℕ} (C₀ : CodeFibre I.Pp.fibre Dp) (O : CodeOps (cutPalB I.toCutPalData)) (hO : OpsLiteral C₀ O)
  (RQℓ : ∀ x : Fin (physTables T R).letters, Mat (cutPalB I.toCutPalData).dim
    (.letter (someL (physLetterT T R) x)) (.tensor codeLetter (.letter (someL (physLetterT T R) x))))
  (hRQℓ : ∀ x, RReal (F := cutPalB I.toCutPalData) (RQℓ x))
  (RQ : ∀ x : Fin (physTables T R).letters, Mat (cutPalB I.toCutPalData).dim
    (.letter (someL (physLetterT T R) x)) (.tensor codeLetter (.letter (someL (physLetterT T R) x))))
  (h_rq : ∀ x, RReal (F := cutPalB I.toCutPalData) (RQ x))
  (hzero : ∀ X Y : Word (PLetter Lf.period),
    RReal (F := cutPalB I.toCutPalData) (0 : Mat (cutPalB I.toCutPalData).dim X Y))
  (e : Fin I.D ≃ Fin Dp)

open scoped Notation.PRo Notation.PσL SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PL_q Notation.HQ_2
  Notation.PΦ_4 Notation.PSig_2 Notation.HS

/-- **The letter operators of the odd generators keep the labels.** -/
theorem cutQ_hGl (H : Bool → ∀ (y : PLetter Lf.period) (l m : I.J₀),
      Matrix (I.Rg.Idx (.letter y) l m) (I.Rg.Idx (.letter y) l m) ℂ)
    (Q : Bool) (x : Fin (physTables T R).letters) (s s' : Fin (pdim PΦ PL x))
    (h : (HQ).gaugeGens PRo PσL H Q x s s' ≠ 0) : coordLabels PΦ PL x s = coordLabels PΦ PL x s' := by
  obtain ⟨p, c, k, rfl, rfl, -⟩ := letterBlocksOp_ne_zero _ h
  rw [coordLabels_totEquiv, coordLabels_totEquiv]

/-- **The letter operators of the odd generators read through the letter columns are the generators in the gauge**
(the hypothesis `hcolG`). -/
theorem cutQ_hcolG (qL qR : LetterOps (Rg := I.Rg)) (Q : Bool) (x : Fin (physTables T R).letters) (a b : I.J₀) :
    colBlocks PΦ PL ((HQ).gaugeGens PRo PσL (fun Q y l m => cond Q qR qL y () 0 0 l m) Q) x a b =
      (FibreGauge.ofLetters I.Rg V (HQ).unitary).U (.letter (PL x)) a b * cond Q qR qL (PL x) () 0 0 a b *
        ((FibreGauge.ofLetters I.Rg V (HQ).unitary).U (.letter (PL x)) a b)ᴴ :=
  (HQ).colBlocks_gaugeGens PRo PσL _ Q x a b

open Classical in
/-- **The letter operators of the odd generators restrict on the live coordinates to the odd generators at the sector
`qSecQ + qSecA`** (the hypothesis `hLG`, `CutGaugeQR.liveGensR` with the grading of the gauge the parity operator of
the carriers, `cutQ_gaugePar`). -/
theorem cutQ_hLG (qL qR : LetterOps (Rg := I.Rg))
    (hHAL : ∀ l m, cond false qR qL (cutL .even) () 0 0 l m = lA l m)
    (hHAR : ∀ l m, cond true qR qL (cutL .even) () 0 0 l m = rA l m)
    (hHX : ∀ b l m, cond false qR qL (cutL (.odd b)) () 0 0 l m = lX b l m ∧
      cond true qR qL (cutL (.odd b)) () 0 0 l m = rX b l m)
    (hHo : ∀ Q y, ¬ CutGaugeQ.IsQY (ρ := PRo) (σ' := PσL) y → ∀ l m, cond Q qR qL y () 0 0 l m = 1)
    (hGrA : ∀ l m, GrA l m = gradingOp (I.par (.letter (cutL .even)) l m))
    (hGrX : ∀ b l m, GrX b l m = gradingOp (I.par (.letter (cutL (.odd b))) l m))
    (Hp : ∀ (y : PLetter Lf.period) (l m : I.J₀), Matrix (I.Rg.Idx (.letter y) l m) (I.Rg.Idx (.letter y) l m) ℂ)
    (hpA : ∀ l m, Hp (cutL .even) l m = GrA l m) (hpX : ∀ b l m, Hp (cutL (.odd b)) l m = GrX b l m)
    (hpo : ∀ y, ¬ CutGaugeQ.IsQY (ρ := PRo) (σ' := PσL) y → ∀ l m, Hp y l m = 1)
    (rS : Fin (physTables T R).letters → Bool) (hrSA : rS ((PRo).letter .even) = true)
    (hrSX : ∀ b, rS ((PRo).letter (.odd b)) = b) :
    LiveGens (fullCoords PΦ PL) ((HQ).gaugeGens PRo PσL (fun Q y l m => cond Q qR qL y () 0 0 l m))
      (fun x => gradingOp (cutQΓc I R V (HQ) Hp x)) (cutQCoordsOf I R (HQ) hlA2 hlX2).live
      (cutQCoordsOf I R (HQ) hlA2 hlX2).Cq
      (fun x t => (HQ).qSecQ PRo PσL hlA2 hlX2 HS x t + (HQ).qSecA PRo PσL hlA2 hlX2 HS x t) rS := by
  have h := hR.liveGensR hlA2 hlX2 HS (fun Q y l m => cond Q qR qL y () 0 0 l m) Hp hHAL hHAR hHX hHo hpA hpX hpo
    rS hrSA hrSX
  have e : (HQ).gaugePar PRo PσL Hp = fun x => gradingOp (cutQΓc I R V (HQ) Hp x) :=
    funext (cutQ_gaugePar I R V (HQ) hGrA hGrX Hp hpA hpX hpo)
  rw [e] at h
  exact h

end PortLaws

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
