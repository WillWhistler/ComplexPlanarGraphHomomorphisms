module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQSplitAt
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQParity
public import SymPlGH.Evaluation.Ordinary.Record.Q.QPhysGenProj
public import SymPlGH.Evaluation.Ordinary.Record.Q.QPhysReaderGens
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The reader projectors and the odd generators at the type-Q cut

See Section 17.

The reader projectors at the cut are the assembled components of the support controls conjugated by the gauge, so
they commute with the letter operators of the odd generators `qL`, `qR` and with the grading of the gauge
(`gLetterComm_physPj`), the parity operator of the carriers (`cutQ_gaugePar`), when the components commute with the
generators and the grading on the fibres (`hc`): the hypothesis `hcomm` of the port laws (`cutQ_hcomm`).

The letter operators `qL`, `qR` and the grading `Hp` are the identity off the letters of type Q, so a family of blocks
commutes with them at every letter when it does on `A` and on the typed `X` and its dual (`cutQ_blocks_comm`). This
gives the hypothesis `hc` from the commutation on the letters of type Q (`cutQ_hc`), and with it `hcomm` at the
generators in the gauge and the parity of the carriers (`cutQ_hcommAt`). The readers of the letters are the components
of their controlled projectors conjugated by the gauge, so they commute with the generators in the gauge read through
the letter columns when the components commute with the letter operators (`cutQ_hrdG`, the hypothesis `hrdG`).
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

section CommLaws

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
  Notation.PΦ_3

/-- **The reader projectors at the type-Q cut commute with the odd generators and the grading of the gauge** (the
hypothesis `hcomm`), when the components of the support controls of the sort letters commute with the generators and
the grading on the fibres (`hc`). -/
theorem cutQ_hcomm (qL qR : LetterOps (Rg := I.Rg))
    (hGrA : ∀ l m, GrA l m = gradingOp (I.par (.letter (cutL .even)) l m))
    (hGrX : ∀ b l m, GrX b l m = gradingOp (I.par (.letter (cutL (.odd b))) l m))
    (Hp : ∀ (y : PLetter Lf.period) (l m : I.J₀), Matrix (I.Rg.Idx (.letter y) l m) (I.Rg.Idx (.letter y) l m) ℂ)
    (hpA : ∀ l m, Hp (cutL .even) l m = GrA l m) (hpX : ∀ b l m, Hp (cutL (.odd b)) l m = GrX b l m)
    (hpo : ∀ y, ¬ CutGaugeQ.IsQY (ρ := PRo) (σ' := PσL) y → ∀ l m, Hp y l m = 1)
    (hc : ∀ x (v : Fin I.D) (b c : I.J₀), IsSortT PRo x →
      (∀ Q, codeCompOf I.C ⟨I.toCutPalData.RQl x, (RQl_rRealB I.toCutPalData x).mem⟩ b c (I.e v) *
          cond Q qR qL (PL x) () 0 0 b c =
        cond Q qR qL (PL x) () 0 0 b c *
          codeCompOf I.C ⟨I.toCutPalData.RQl x, (RQl_rRealB I.toCutPalData x).mem⟩ b c (I.e v)) ∧
      codeCompOf I.C ⟨I.toCutPalData.RQl x, (RQl_rRealB I.toCutPalData x).mem⟩ b c (I.e v) * Hp (PL x) b c =
        Hp (PL x) b c * codeCompOf I.C ⟨I.toCutPalData.RQl x, (RQl_rRealB I.toCutPalData x).mem⟩ b c (I.e v))
    {kt : ℕ} (z : Fin kt → Fin I.D) (t' : ℕ) :
    GLetterComm (fullCoords PΦ PL) (hQ.gaugeGens PRo PσL (fun Q y l m => cond Q qR qL y () 0 0 l m))
      (fun x => gradingOp (cutQΓc I R V hQ Hp x))
      fun x => physPj T R (cutPalB I.toCutPalData) PΦ (CodeFibre.gauge I.Pp GG I.C) I.toCutPalData.RQl
        (RQl_rRealB I.toCutPalData) I.e z x t' := by
  have h := gLetterComm_physPj T R (cutPalB I.toCutPalData) I.Pp GG I.C I.toCutPalData.RQl
    (RQl_rRealB I.toCutPalData) I.e (fun Q x a b => cond Q qR qL (PL x) () 0 0 a b) (fun x a b => Hp (PL x) a b) hc
    z t'
  have e : (fun x => gradingOp (cutQΓc I R V hQ Hp x)) = hQ.gaugePar PRo PσL Hp :=
    (funext (cutQ_gaugePar I R V hQ hGrA hGrX Hp hpA hpX hpo)).symm
  rw [e]
  exact h

section Blocks

open scoped Notation.HS

variable (qL qR : LetterOps (Rg := I.Rg))
  (Hp : ∀ (y : PLetter Lf.period) (l m : I.J₀), Matrix (I.Rg.Idx (.letter y) l m) (I.Rg.Idx (.letter y) l m) ℂ)

/-- **A family of blocks commutes with the letter operators and the grading at every letter when it does on the
letters of type Q**: off them both are the identity. -/
theorem cutQ_blocks_comm
    (K : ∀ (x : Fin (physTables T R).letters) (b c : I.J₀),
      Matrix (I.Rg.Idx (.letter (PL x)) b c) (I.Rg.Idx (.letter (PL x)) b c) ℂ)
    (hHo : ∀ Q y, ¬ CutGaugeQ.IsQY (ρ := PRo) (σ' := PσL) y → ∀ l m, cond Q qR qL y () 0 0 l m = 1)
    (hpo : ∀ y, ¬ CutGaugeQ.IsQY (ρ := PRo) (σ' := PσL) y → ∀ l m, Hp y l m = 1)
    (hQc : ∀ (k : CompiledLetter Lf.period), (k = .even ∨ k = .odd true ∨ k = .odd false) → ∀ l m,
      (∀ Q, K ((PRo).letter k) l m * cond Q qR qL (PL ((PRo).letter k)) () 0 0 l m =
        cond Q qR qL (PL ((PRo).letter k)) () 0 0 l m * K ((PRo).letter k) l m) ∧
      K ((PRo).letter k) l m * Hp (PL ((PRo).letter k)) l m = Hp (PL ((PRo).letter k)) l m * K ((PRo).letter k) l m)
    (x : Fin (physTables T R).letters) (b c : I.J₀) :
    (∀ Q, K x b c * cond Q qR qL (PL x) () 0 0 b c = cond Q qR qL (PL x) () 0 0 b c * K x b c) ∧
      K x b c * Hp (PL x) b c = Hp (PL x) b c * K x b c := by
  by_cases hq : CutGaugeQ.IsQY (ρ := PRo) (σ' := PσL) (PL x)
  · have key : ∀ k : CompiledLetter Lf.period, (k = .even ∨ k = .odd true ∨ k = .odd false) →
        PL x = PL ((PRo).letter k) →
        (∀ Q, K x b c * cond Q qR qL (PL x) () 0 0 b c = cond Q qR qL (PL x) () 0 0 b c * K x b c) ∧
          K x b c * Hp (PL x) b c = Hp (PL x) b c * K x b c := by
      intro k hk h
      obtain rfl : x = (PRo).letter k := HS (Option.some.inj h)
      exact hQc k hk b c
    rcases hq with h | h | h
    · exact key .even (Or.inl rfl) h
    · exact key (.odd true) (Or.inr (Or.inl rfl)) h
    · exact key (.odd false) (Or.inr (Or.inr rfl)) h
  · refine ⟨fun Q => ?_, ?_⟩
    · rw [hHo Q _ hq b c, Matrix.mul_one, Matrix.one_mul]
    · rw [hpo _ hq b c, Matrix.mul_one, Matrix.one_mul]

/-- **The components of the support controls commute with the letter operators of the odd generators and with the
grading at every letter** (the hypothesis `hc` of `cutQ_hcomm`) when they do on the letters of type Q. -/
theorem cutQ_hc
    (hHo : ∀ Q y, ¬ CutGaugeQ.IsQY (ρ := PRo) (σ' := PσL) y → ∀ l m, cond Q qR qL y () 0 0 l m = 1)
    (hpo : ∀ y, ¬ CutGaugeQ.IsQY (ρ := PRo) (σ' := PσL) y → ∀ l m, Hp y l m = 1)
    (hQc : ∀ (k : CompiledLetter Lf.period), (k = .even ∨ k = .odd true ∨ k = .odd false) → ∀ (v : Fin I.D) l m,
      (∀ Q, codeCompOf I.C ⟨I.toCutPalData.RQl ((PRo).letter k), (RQl_rRealB I.toCutPalData _).mem⟩ l m (I.e v) *
          cond Q qR qL (PL ((PRo).letter k)) () 0 0 l m =
        cond Q qR qL (PL ((PRo).letter k)) () 0 0 l m *
          codeCompOf I.C ⟨I.toCutPalData.RQl ((PRo).letter k), (RQl_rRealB I.toCutPalData _).mem⟩ l m (I.e v)) ∧
      codeCompOf I.C ⟨I.toCutPalData.RQl ((PRo).letter k), (RQl_rRealB I.toCutPalData _).mem⟩ l m (I.e v) *
          Hp (PL ((PRo).letter k)) l m =
        Hp (PL ((PRo).letter k)) l m *
          codeCompOf I.C ⟨I.toCutPalData.RQl ((PRo).letter k), (RQl_rRealB I.toCutPalData _).mem⟩ l m (I.e v))
    (x : Fin (physTables T R).letters) (v : Fin I.D) (b c : I.J₀) (_hx : IsSortT PRo x) :
    (∀ Q, codeCompOf I.C ⟨I.toCutPalData.RQl x, (RQl_rRealB I.toCutPalData x).mem⟩ b c (I.e v) *
          cond Q qR qL (PL x) () 0 0 b c =
        cond Q qR qL (PL x) () 0 0 b c *
          codeCompOf I.C ⟨I.toCutPalData.RQl x, (RQl_rRealB I.toCutPalData x).mem⟩ b c (I.e v)) ∧
      codeCompOf I.C ⟨I.toCutPalData.RQl x, (RQl_rRealB I.toCutPalData x).mem⟩ b c (I.e v) * Hp (PL x) b c =
        Hp (PL x) b c * codeCompOf I.C ⟨I.toCutPalData.RQl x, (RQl_rRealB I.toCutPalData x).mem⟩ b c (I.e v) :=
  cutQ_blocks_comm I R qL qR Hp
    (fun x b c => codeCompOf I.C ⟨I.toCutPalData.RQl x, (RQl_rRealB I.toCutPalData x).mem⟩ b c (I.e v)) hHo hpo
    (fun k hk l m => hQc k hk v l m) x b c

/-- **The reader projectors at the type-Q cut commute with the odd generators in the gauge and the parity of the
carriers** (the hypothesis `hcomm` of `CutQPortLaws`, at `Ggen := gaugeGens` of `cond · qR qL` and `Γc := cutQΓc Hp`),
when on the letters of type Q the components of the support controls commute with the letter operators and the
grading (`cutQ_hc`). -/
theorem cutQ_hcommAt
    (hGrA : ∀ l m, GrA l m = gradingOp (I.par (.letter (cutL .even)) l m))
    (hGrX : ∀ b l m, GrX b l m = gradingOp (I.par (.letter (cutL (.odd b))) l m))
    (hpA : ∀ l m, Hp (cutL .even) l m = GrA l m) (hpX : ∀ b l m, Hp (cutL (.odd b)) l m = GrX b l m)
    (hHo : ∀ Q y, ¬ CutGaugeQ.IsQY (ρ := PRo) (σ' := PσL) y → ∀ l m, cond Q qR qL y () 0 0 l m = 1)
    (hpo : ∀ y, ¬ CutGaugeQ.IsQY (ρ := PRo) (σ' := PσL) y → ∀ l m, Hp y l m = 1)
    (hQc : ∀ (k : CompiledLetter Lf.period), (k = .even ∨ k = .odd true ∨ k = .odd false) → ∀ (v : Fin I.D) l m,
      (∀ Q, codeCompOf I.C ⟨I.toCutPalData.RQl ((PRo).letter k), (RQl_rRealB I.toCutPalData _).mem⟩ l m (I.e v) *
          cond Q qR qL (PL ((PRo).letter k)) () 0 0 l m =
        cond Q qR qL (PL ((PRo).letter k)) () 0 0 l m *
          codeCompOf I.C ⟨I.toCutPalData.RQl ((PRo).letter k), (RQl_rRealB I.toCutPalData _).mem⟩ l m (I.e v)) ∧
      codeCompOf I.C ⟨I.toCutPalData.RQl ((PRo).letter k), (RQl_rRealB I.toCutPalData _).mem⟩ l m (I.e v) *
          Hp (PL ((PRo).letter k)) l m =
        Hp (PL ((PRo).letter k)) l m *
          codeCompOf I.C ⟨I.toCutPalData.RQl ((PRo).letter k), (RQl_rRealB I.toCutPalData _).mem⟩ l m (I.e v))
    {kt : ℕ} (z : Fin kt → Fin I.D) (t' : ℕ) :
    GLetterComm (fullCoords PΦ PL) (hQ.gaugeGens PRo PσL (fun Q y l m => cond Q qR qL y () 0 0 l m))
      (fun x => gradingOp (cutQΓc I R V hQ Hp x))
      fun x => physPj T R (cutPalB I.toCutPalData) PΦ (CodeFibre.gauge I.Pp GG I.C) I.toCutPalData.RQl
        (RQl_rRealB I.toCutPalData) I.e z x t' :=
  cutQ_hcomm I R hQ qL qR hGrA hGrX Hp hpA hpX hpo (cutQ_hc I R qL qR Hp hHo hpo hQc) z t'

/-- **The readers of the letters at the type-Q cut commute with the odd generators in the gauge at their only
position** (the hypothesis `hrdG` of `CutQPortLaws`): the reader of a letter is the component of its controlled
projector conjugated by the gauge (`codeCompOf_gauge`), and the generators read through the letter columns are the
letter operators conjugated by the gauge (`colBlocks_gaugeGens`), so they commute when on the letters of type Q the
components commute with the letter operators (`gsHolds_physFam_reader`). -/
theorem cutQ_hrdG
    (hHo : ∀ Q y, ¬ CutGaugeQ.IsQY (ρ := PRo) (σ' := PσL) y → ∀ l m, cond Q qR qL y () 0 0 l m = 1)
    (hQr : ∀ (k : CompiledLetter Lf.period), (k = .even ∨ k = .odd true ∨ k = .odd false) → ∀ (v : Fin I.D) l m Q,
      codeCompOf I.C ⟨I.RQ ((PRo).letter k), (RQ_rRealB I.toCutPalData _).mem⟩ l m (I.e v) *
          cond Q qR qL (PL ((PRo).letter k)) () 0 0 l m =
        cond Q qR qL (PL ((PRo).letter k)) () 0 0 l m *
          codeCompOf I.C ⟨I.RQ ((PRo).letter k), (RQ_rRealB I.toCutPalData _).mem⟩ l m (I.e v))
    (Zp : ∀ x : Fin (physTables T R).letters, Matrix (Fin (pdim PΦ PL x)) (Fin (pdim PΦ PL x)) ℂ)
    (z : List (Fin I.D)) (x : Fin (physTables T R).letters) (r : TagRefs) (b d : I.J₀) (Q : Bool) :
    GSHolds PΦ PL (hQ.gaugeGens PRo PσL (fun Q y l m => cond Q qR qL y () 0 0 l m)) Zp
      (physFam T R (cutPalB I.toCutPalData) (gRZ T R I.toCutPalData.Z) (gRZ_rRealB I.toCutPalData T R) PΦ
        (fun (x : Fin (physTables T R).letters) (v : Fin I.D) (b c : I.J₀) =>
          codeCompOf (CodeFibre.gauge I.Pp GG I.C) ⟨I.RQ x, (RQ_rRealB I.toCutPalData x).mem⟩ b c (I.e v))
        z (Fin.natAdd _ x, r) b d) (.comm Q Q 0 false 0 0) := by
  refine gsHolds_physFam_reader T R (cutPalB I.toCutPalData) (I.Pp.gauge GG) (gRZ T R I.toCutPalData.Z)
    (gRZ_rRealB I.toCutPalData T R) _ _ Zp (fun Q x v b d => ?_) z x r b d Q
  have hb : codeCompOf I.C ⟨I.RQ x, (RQ_rRealB I.toCutPalData x).mem⟩ b d (I.e v) *
        cond Q qR qL (PL x) () 0 0 b d =
      cond Q qR qL (PL x) () 0 0 b d * codeCompOf I.C ⟨I.RQ x, (RQ_rRealB I.toCutPalData x).mem⟩ b d (I.e v) :=
    (cutQ_blocks_comm I R qL qR
      (fun y l m => (1 : Matrix (I.Rg.Idx (.letter y) l m) (I.Rg.Idx (.letter y) l m) ℂ))
      (fun x b c => codeCompOf I.C ⟨I.RQ x, (RQ_rRealB I.toCutPalData x).mem⟩ b c (I.e v)) hHo
      (fun _ _ _ _ => rfl)
      (fun k hk l m => ⟨hQr k hk v l m, by rw [Matrix.mul_one, Matrix.one_mul]⟩) x b d).1 Q
  rw [hQ.colBlocks_gaugeGens PRo PσL _ Q x b d, codeCompOf_gauge]
  exact conj_comm_of_comm _ _ _ ((FibreGauge.ofLetters I.Rg V hQ.unitary).U_unitary _ b d).1 hb.symm

end Blocks

end CommLaws

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
