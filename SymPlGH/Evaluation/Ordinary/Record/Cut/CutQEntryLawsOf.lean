module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQSplitAt
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutAssemblyProof
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The entries of the gauged fibre at the type-Q cut

Lemma 17.26 (the entries of the evaluation lie in the record field).

The field range of the embedding of a physical record field is closed under `star` (`PhysRecordField.star_mem_range`),
so the gauge by a unitary family with entries in it keeps entries in it (`codeCompOf_gauge_entriesIn`,
`gauge_map_entriesIn`, `gauge_J_entriesIn`); the support controls are the controlled projectors divided by their
scales. So the entries of the controlled projectors, the unitors, the coupon maps and the tensor maps of the gauged
fibre at the type-Q cut lie in the field range (`cutQEntryLaws_of`, the premises `CutQEntryLaws` of `cutQ_hK`).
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

section EntryLaws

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


open scoped SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PL_q Notation.PSig_2 Notation.KR

/-- **The entries of the gauged fibre at the type-Q cut lie in the field range** (the premises `CutQEntryLaws` of
`cutQ_hK`), when those of the gauge `V`, of the tensor maps and joinings along the suffixes of the words of the atoms,
of the unitors, of the coupon maps and of the components of the controlled projectors of the fibre do, and the scales
of the controlled projectors lie in it. -/
theorem cutQEntryLaws_of (hVK : ∀ y l m, EntriesIn KR (V y l m))
    (hJK : ∀ (a : Fin (PSig).coupons) (x : Fin (physTables T R).letters) (w : List (Fin (physTables T R).letters)),
      ((x :: w) <:+ (PSig).input a ∨ (x :: w) <:+ (PSig).output a) → ∀ l m : I.J₀,
      EntriesIn KR (I.Rg.J (.letter (PL x)) (ofList PL w) l m) ∧
        EntriesIn KR (I.Rg.J (ofList PL [x]) (ofList PL w) l m) ∧
        EntriesIn KR (I.Rg.map (appInv (F := cutPalB I.toCutPalData) PL [x] w) l m))
    (hUK : ∀ (x : Fin (physTables T R).letters) (l m : I.J₀),
      EntriesIn KR (I.Rg.map ⟨_, mem_unitR_symm (.letter (PL x))⟩ l m) ∧
        EntriesIn KR (I.Rg.map ⟨_, mem_unitR' (.letter (PL x))⟩ l m))
    (hGK : ∀ c h (l m : I.J₀),
      EntriesIn KR (I.Rg.map ⟨gRZ T R I.toCutPalData.Z c h, (gRZ_rRealB I.toCutPalData T R c h).mem⟩ l m))
    (hQK : ∀ x (b c : I.J₀) (v : Fin I.D),
      EntriesIn KR (codeCompOf I.C ⟨I.RQ x, (RQ_rRealB I.toCutPalData x).mem⟩ b c (I.e v)))
    (hSK : ∀ x, I.rqScale x ∈ KR) :
    CutQEntryLaws (I := I) (R := R) (hQ := hQ) (C₀ := I.C) (RQℓ := I.toCutPalData.RQl)
      (hRQℓ := RQl_rRealB I.toCutPalData) (RQ := I.RQ) (h_rq := RQ_rRealB I.toCutPalData) := by
  have hK : ∀ z ∈ KR, star z ∈ KR := fun z hz => PhysRecordField.star_mem_range R hz
  have hQ' : ∀ x b c i, EntriesIn KR (codeCompOf (CodeFibre.gauge I.Pp (FibreGauge.ofLetters I.Rg V hQ.unitary) I.C)
      ⟨I.RQ x, (RQ_rRealB I.toCutPalData x).mem⟩ b c i) := fun x b c i =>
    codeCompOf_gauge_entriesIn I.C hK V hQ.unitary hVK _ b c i
      ((congrArg (fun j => EntriesIn KR (codeCompOf I.C ⟨I.RQ x, (RQ_rRealB I.toCutPalData x).mem⟩ b c j))
        (I.e.apply_symm_apply i)).mp (hQK x b c (I.e.symm i)))
  exact
    { hKs := hK
      hQl := fun x b c i => codeCompOf_smul_entriesIn
        (CodeFibre.gauge I.Pp (FibreGauge.ofLetters I.Rg V hQ.unitary) I.C) (inv_mem (hSK x))
        ⟨I.RQ x, (RQ_rRealB I.toCutPalData x).mem⟩ b c i (hQ' x b c i)
      hQc := hQ'
      hU := fun x b c => ⟨gauge_map_entriesIn I.Rg V hQ.unitary hK hVK _ b c (hUK x b c).1,
        gauge_map_entriesIn I.Rg V hQ.unitary hK hVK _ b c (hUK x b c).2⟩
      hG := fun c h b d => gauge_map_entriesIn I.Rg V hQ.unitary hK hVK _ b d (hGK c h b d)
      hJ := fun a x w h b c => gauge_J_entriesIn I.Rg V hQ.unitary hK hVK _ _ b c (hJK a.1 x w h b c).2.1
      hAp := fun a x w h b c => gauge_map_entriesIn I.Rg V hQ.unitary hK hVK _ b c (hJK a.1 x w h b c).2.2
      hJL := fun a x w h b c => gauge_J_entriesIn I.Rg V hQ.unitary hK hVK _ _ b c (hJK a.1 x w h b c).1 }

end EntryLaws

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
