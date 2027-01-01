module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQSplitAt
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQParity
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The totals of the bit blocks at the type-Q cut

See Section 17.

With the parity `cutQΓ` of the coordinates in the gauge, the parity `cutQΓc` of their carriers, the correction
`cutQγ` and the parity `cutQgl` of the lines, the premises `CutQParLaws` of `cutQ_hpar` hold at the type-Q cut
(`cutQParLaws_of`): `cutQ_hs`, `cutQ_hγ`, `cutQ_hgl0`, `cutQ_hl`, `cutQ_hΓP`, `cutQ_hΨF`, `cutQ_hzc`.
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

section ParLaws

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

variable (hQ : CutGaugeQ (physRoles T R) I.Pp (physLetterT T R) (cutLB T R) I.mL I.mR (I.Tf (cutL .even))
    (I.ιA (cutL .even)) I.blkOf (fun b l m => I.readProjL R (.odd b) l m) V famA multA rowA colA blkX rowX colX
    multX liveX πX lA GrA lX rX GrX (qMultStd K₀))
  (hlA2 : ∀ l m, lA l m * lA l m = 1) (hlX2 : ∀ b l m, lX b l m * lX b l m = I.readProjL R (.odd b) l m)

open scoped Notation.PRo Notation.PσL

/-- **The totals of the bit blocks at the type-Q cut** (the premises `CutQParLaws` of `cutQ_hpar` at the parities
`cutQΓ`, `cutQΓc`, `cutQγ`, `cutQgl` of the gauge), the gradings of the gauge being those of the fibre (`hGrA`, `hGrX`)
and `Hp` the gradings on the letters of type Q and one elsewhere (`hpA`, `hpX`, `hpo`). -/
theorem cutQParLaws_of (hGrA : ∀ l m, GrA l m = gradingOp (I.par (.letter (cutL .even)) l m))
    (hGrX : ∀ b l m, GrX b l m = gradingOp (I.par (.letter (cutL (.odd b))) l m))
    (Hp : ∀ (y : PLetter Lf.period) (l m : I.J₀), Matrix (I.Rg.Idx (.letter y) l m) (I.Rg.Idx (.letter y) l m) ℂ)
    (hpA : ∀ l m, Hp (cutL .even) l m = GrA l m) (hpX : ∀ b l m, Hp (cutL (.odd b)) l m = GrX b l m)
    (hpo : ∀ y, ¬ CutGaugeQ.IsQY (ρ := PRo) (σ' := PσL) y → ∀ l m, Hp y l m = 1) :
    CutQParLaws (I := I) (R := R) (hQ := hQ) (hlA2 := hlA2) (hlX2 := hlX2) (C₀ := I.C) (RQℓ := I.toCutPalData.RQl)
      (hRQℓ := RQl_rRealB I.toCutPalData) (RQ := I.RQ) (h_rq := RQ_rRealB I.toCutPalData) (e := I.e)
      (Γ := cutQΓ I R V hQ) (Γc := cutQΓc I R V hQ Hp) (γ := cutQγ I R V hQ Hp) (gl := cutQgl I R) where
  hs := cutQ_hs I R V hQ Hp
  hγ := cutQ_hγ I R V hQ hGrA hGrX Hp hpA hpX hpo
  hgl0 := cutQ_hgl0 I R
  hl := cutQ_hl I R V hQ
  hΓP := fun z x t => cutQ_hΓP I R V hQ hGrA hGrX z x t
  hΨF := fun z a b d => cutQ_hΨF I R V hQ hGrA hGrX z a b d
  hzc := fun x t s h => cutQ_hzc I R V hQ Hp x t s h

end ParLaws

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
