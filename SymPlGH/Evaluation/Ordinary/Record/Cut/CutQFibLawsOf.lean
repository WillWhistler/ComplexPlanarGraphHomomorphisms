module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQReadLaws
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQTagLaws
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQPlainSteps
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The fibre laws at the type-Q cut

See Lemma 17.27.

At the projectors `cutQPt` of the tags of a coherent matrix-unit gauge of type Q the reader projectors are the
projectors of the tags (`cutQ_hPj`), the ports of the guarded roles and the nonzero entries of the plain roles step
their labels as their laws prescribe (`cut_hinQ`, `cut_houtQ`, `cut_hioQ`, at any encoding of the coordinates), and the
components of the readers of the sort letters vanish off the steps of their tags (`cutQ_hrd`): the premises
`CutQFibLaws` of `cutQ_hfib` (`cutQFibLaws_of`).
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
open Matrix
open scoped Matrix Kronecker BigOperators

namespace Ribbon

section FibLaws

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0}
  [NeZero Lf.period] {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀} (I : CutRecordInputs T)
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


open scoped Notation.PσL SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PL_q

/-- **An encoding of the coordinates of the letters at the cut.** -/
def cutQEnc : ∀ x : Fin (physTables T R).letters,
    I.J₀ × I.J₀ × I.Gy (someL PσL x) × Fin (I.M (someL PσL x)) ↪
      Fin (Fintype.card (Σ y : Fin (physTables T R).letters,
        I.J₀ × I.J₀ × I.Gy (someL PσL y) × Fin (I.M (someL PσL y))) + 1) := fun x =>
  ⟨fun t => Fin.castSucc (Fintype.equivFin _ ⟨x, t⟩), fun t t' h => by
    have h' := (Fintype.equivFin _).injective (Fin.castSucc_injective _ h)
    exact eq_of_heq (Sigma.mk.inj h').2⟩

/-- **The fibre laws at the type-Q cut** (the premises `CutQFibLaws` of `cutQ_hfib` at the projectors `cutQPt` of the
tags). -/
theorem cutQFibLaws_of (hμ : I.μ = 2) :
    CutQFibLaws (I := I.toCutRecordCore) (R := R) (hQ := hQ) (C₀ := I.C) (RQℓ := I.toCutPalData.RQl)
      (hRQℓ := RQl_rRealB I.toCutPalData) (RQ := I.RQ) (h_rq := RQ_rRealB I.toCutPalData) (e := I.e)
      (Pt := cutQPt I.toCutRecordCore R hQ) where
  hPj := fun z => cutQ_hPj I.toCutRecordCore R hQ hμ z
  hin := fun k hk τ p i hfit hne => cut_hinQ I.toCutRecordCore R hμ hQ (cutQEnc I R) k hk τ p i hfit hne
  hout := fun k hk τ q o hfit hne =>
    cut_houtQ I.toCutRecordCore R hμ hQ (cutQEnc I R) k hk τ q o hfit hne
  hio := fun k hk τ l c p q o i hne hp0 hpl hq0 hql ho hi =>
    cut_hioQ I.toCutRecordCore R hμ hQ (cutQEnc I R)
      (fun x v b c => codeCompOf (CodeFibre.gauge I.Pp (FibreGauge.ofLetters I.Rg V hQ.unitary) I.C)
        ⟨I.RQ x, (RQ_rRealB I.toCutPalData x).mem⟩ b c (I.e v)) k hk τ l c p q o i hne hp0 hpl hq0 hql ho hi
  hrd := fun x v b c hx hc => cutQ_hrd I R hQ x v b c hx hc

end FibLaws

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
