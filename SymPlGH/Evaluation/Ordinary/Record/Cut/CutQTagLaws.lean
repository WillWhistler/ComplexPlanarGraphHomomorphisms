module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQSplitAt
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQGaugeTags
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QGaugeShift
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The projectors of the tags at the type-Q cut

See Lemma 17.27.

In a coherent matrix-unit gauge of type Q the reader projectors are the projectors of the tags of the gauge
(`cutPhysPjQ`), at the projectors `cutQPt` of the tags. These step the labels in their supports by the tags
(`gaugePt_shift` with the gauge data of the tags `cutGaugeTagsQ`), the typed `X` stepping its labels by its tag
(`cutQ_hptX`, from the components of its support control), and on `A` they hold the coordinates of the tag
(`famA_of_inSupp_gaugePt`). These are the hypotheses `hPj`, `hshift` and `hPtA` of the split data (`cutQ_hPj`,
`cutQ_hshift`, `cutQ_hPtA`).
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

section TagLaws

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


open scoped Notation.PRo Notation.PσL SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PL_q Notation.GG_3
  Notation.PΦ_3 SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PX

/-- **The projectors of the tags of the gauge at the type-Q cut.** -/
abbrev cutQPt : ∀ x : Fin (physTables T R).letters, Fin I.D → Matrix (Fin (pdim PΦ PL x)) (Fin (pdim PΦ PL x)) ℂ :=
  gaugePt PRo I.Pp GG PσL (cutFam PRo PσL famA (cutDflt I)) I.tagIx (PX)

/-- **The reader projectors at the type-Q cut are the projectors of the tags of the gauge** (the hypothesis `hPj`). -/
theorem cutQ_hPj (hμ : I.μ = 2) {k : ℕ} (z : Fin k → Fin I.D) :
    physPj T R (cutPalB I.toCutPalData) PΦ (CodeFibre.gauge I.Pp GG I.C) I.toCutPalData.RQl
      (RQl_rRealB I.toCutPalData) I.e z = ptAt PΦ PL (cutQPt I R hQ) (List.ofFn z) :=
  cutPhysPjQ I R hμ hQ z

/-- **The reader projector of a typed `X` at the type-Q cut steps the labels by its tag** (`physPtX_supp` with the
components of the support control vanishing off the step, `CutRecordCore.h_rq_xl`). -/
theorem cutQ_hptX (b : Bool) (v : Fin I.D) (s : Fin (pdim PΦ PL ((PRo).letter (.odd b))))
    (h : InSupp ((PX) ((PRo).letter (.odd b)) v) s) :
    (coordLabels PΦ PL ((PRo).letter (.odd b)) s).2 = I.tagTr v • (coordLabels PΦ PL ((PRo).letter (.odd b)) s).1 :=
  physPtX_supp (T := T) (R := R) (F := cutPalB I.toCutPalData) (Pp := I.Pp) (gg := GG) (C₀ := I.C)
    (RQℓ := I.toCutPalData.RQl) (hRQℓ := RQl_rRealB I.toCutPalData) (e := I.e) (tagTr := I.tagTr)
    (fun o v b c hc => I.h_rq_xl o v b c hc) b v s h

/-- **The projectors of the tags of the gauge step the labels by the tags** (the hypothesis `hshift`;
`gaugePt_shift` with `cutQ_hptX`). -/
theorem cutQ_hshift (hμ : I.μ = 2) (x : Fin (physTables T R).letters) (v : Fin I.D) (s : Fin (pdim PΦ PL x))
    (hx : IsSortT PRo x) (h : InSupp (cutQPt I R hQ x v) s) :
    (coordLabels PΦ PL x s).2 = (tagSteps I.tagTr v : Equiv.Perm I.J₀) • (coordLabels PΦ PL x s).1 :=
  gaugePt_shift (ρ := PRo) (tagTr := I.tagTr) (lineR := I.lineR) (trXL := cutTrXL) (P := I.Pp) (gg := GG)
    (σ' := PσL) (Tf := I.Tf) (grOf := I.grOf) (tagged := (· = cutL .even)) (fam := cutFam PRo PσL famA (cutDflt I))
    (mult := multMUQ PRo PσL (cut_hmaq I hμ) I.hM rowA colA multA) (tagIx := I.tagIx) (ptX := PX)
    (cutGaugeTagsQ I R hμ hQ) (cutQ_hptX I R hQ) x v s hx h

/-- **The projectors of the tags of the gauge on `A` hold the coordinates of the tag** (the hypothesis `hPtA` with the
tags `I.tagIx` of `A`). -/
theorem cutQ_hPtA (v : Fin I.D) (p : I.J₀ × I.J₀) (c : I.Rg.Idx (.letter (cutL .even)) p.1 p.2)
    (h : InSupp (cutQPt I R hQ ((PRo).letter .even) v) (totEquiv PΦ PL ((PRo).letter .even) ⟨p, c⟩)) :
    famA p.1 p.2 c = I.tagIx ((PRo).letter .even) v :=
  famA_of_inSupp_gaugePt PRo I.Pp GG PσL famA (cutDflt I) I.tagIx (PX) v p c h

end TagLaws

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
