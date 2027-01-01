module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQSplitAt
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutAssemblyProof
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The readers at the type-Q cut

See Lemma 17.27.

In the gauge the components of the controlled projectors are conjugated by the unitary gauge (`codeCompOf_gauge`).
On `A` they are the tags (`cutRecord_hRQA`), which step the labels by their grades, the transitions of the tags
(`TagFamilies.shift`, `CutRecordCore.htagGrade`); on a typed `X` they vanish off the step by the tag
(`CutRecordCore.hRQX`). So the components of the readers of the sort letters vanish off the steps of their tags
(`cutQ_hrd`, the hypothesis `hrd`). The support controls absorb the controlled projectors on both sides
(`cutRecord_hAbsQ`), also in the gauge (`cutQ_hkeepL`, `cutQ_hkeepR`, the hypotheses `hkeepL`, `hkeepR`).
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

section ReadLaws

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


open scoped Notation.PRo SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PL_q Notation.GG_3

set_option hygiene false in
local notation "PC" => (CodeFibre.gauge I.Pp (FibreGauge.ofLetters I.Rg V hQ.unitary) I.C)

/-- **The components of the readers of the sort letters at the type-Q cut vanish off the steps of their tags** (the
hypothesis `hrd`). -/
theorem cutQ_hrd (x : Fin (physTables T R).letters) (v : Fin I.D) (b c : I.J₀) (hx : IsSortT PRo x)
    (hc : c ≠ I.tagTr v • b) : codeCompOf (PC) ⟨I.RQ x, (RQ_rRealB I.toCutPalData x).mem⟩ b c (I.e v) = 0 := by
  rcases physSort_cases T R x hx with rfl | ⟨o, rfl⟩
  · rw [codeCompOf_gauge, cutRecord_hRQA T I R _ v b c hx (fun o h => letter_odd_ne_even PRo o h)]
    by_cases h0 : I.Tf (PL ((PRo).letter .even)) (I.tagIx ((PRo).letter .even) v) b c = 0
    · rw [h0, Matrix.mul_zero, Matrix.zero_mul]
    · exfalso
      have hs := I.TF.shift _ rfl _ _ _ h0
      exact hc (hs.trans (congrArg (· • b) (I.htagGrade v)))
  · have h0 : codeCompOf I.C ⟨I.RQ ((PRo).letter (.odd o)), (RQ_rRealB I.toCutPalData _).mem⟩ b c (I.e v) = 0 :=
      I.hRQX o v b c hc
    rw [codeCompOf_gauge, h0, Matrix.mul_zero, Matrix.zero_mul]

/-- **The support controls absorb the controlled projectors from the left in the gauge** (the hypothesis `hkeepL`). -/
theorem cutQ_hkeepL (x : Fin (physTables T R).letters) (v : Fin I.D) (b c : I.J₀) (hx : IsSortT PRo x) :
    codeCompOf (PC) ⟨I.toCutPalData.RQl x, (RQl_rRealB I.toCutPalData x).mem⟩ b c (I.e v) *
        codeCompOf (PC) ⟨I.RQ x, (RQ_rRealB I.toCutPalData x).mem⟩ b c (I.e v) =
      codeCompOf (PC) ⟨I.RQ x, (RQ_rRealB I.toCutPalData x).mem⟩ b c (I.e v) := by
  rw [codeCompOf_gauge, codeCompOf_gauge]
  have hU := ((GG).U_unitary (.letter (PL x)) b c).1
  calc (GG).U _ b c * codeCompOf I.C ⟨I.toCutPalData.RQl x, (RQl_rRealB I.toCutPalData x).mem⟩ b c (I.e v) *
          ((GG).U _ b c)ᴴ * ((GG).U _ b c * codeCompOf I.C ⟨I.RQ x, (RQ_rRealB I.toCutPalData x).mem⟩ b c (I.e v) *
          ((GG).U _ b c)ᴴ) =
        (GG).U _ b c * (codeCompOf I.C ⟨I.toCutPalData.RQl x, (RQl_rRealB I.toCutPalData x).mem⟩ b c (I.e v) *
          (((GG).U _ b c)ᴴ * (GG).U _ b c) *
          codeCompOf I.C ⟨I.RQ x, (RQ_rRealB I.toCutPalData x).mem⟩ b c (I.e v)) * ((GG).U _ b c)ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hU, Matrix.mul_one, (cutRecord_hAbsQ T I R x v b c hx).1]

/-- **The support controls absorb the controlled projectors from the right in the gauge** (the hypothesis
`hkeepR`). -/
theorem cutQ_hkeepR (x : Fin (physTables T R).letters) (v : Fin I.D) (b c : I.J₀) (hx : IsSortT PRo x) :
    codeCompOf (PC) ⟨I.RQ x, (RQ_rRealB I.toCutPalData x).mem⟩ b c (I.e v) *
        codeCompOf (PC) ⟨I.toCutPalData.RQl x, (RQl_rRealB I.toCutPalData x).mem⟩ b c (I.e v) =
      codeCompOf (PC) ⟨I.RQ x, (RQ_rRealB I.toCutPalData x).mem⟩ b c (I.e v) := by
  rw [codeCompOf_gauge, codeCompOf_gauge]
  have hU := ((GG).U_unitary (.letter (PL x)) b c).1
  calc (GG).U _ b c * codeCompOf I.C ⟨I.RQ x, (RQ_rRealB I.toCutPalData x).mem⟩ b c (I.e v) *
          ((GG).U _ b c)ᴴ * ((GG).U _ b c *
          codeCompOf I.C ⟨I.toCutPalData.RQl x, (RQl_rRealB I.toCutPalData x).mem⟩ b c (I.e v) * ((GG).U _ b c)ᴴ) =
        (GG).U _ b c * (codeCompOf I.C ⟨I.RQ x, (RQ_rRealB I.toCutPalData x).mem⟩ b c (I.e v) *
          (((GG).U _ b c)ᴴ * (GG).U _ b c) *
          codeCompOf I.C ⟨I.toCutPalData.RQl x, (RQl_rRealB I.toCutPalData x).mem⟩ b c (I.e v)) *
          ((GG).U _ b c)ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hU, Matrix.mul_one, (cutRecord_hAbsQ T I R x v b c hx).2]

end ReadLaws

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
