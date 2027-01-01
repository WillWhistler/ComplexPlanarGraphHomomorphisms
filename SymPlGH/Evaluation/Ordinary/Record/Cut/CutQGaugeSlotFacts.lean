module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQGaugeTags
public import SymPlGH.Evaluation.Ordinary.Record.PhysMatrixUnitConds
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QLiveUnitLaws
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The units of the slots and the projectors of the typed `X` at the cut, type Q

See Lemma 17.27.

The components of the support control of a typed `X` commute with the units of its letter (`cutQ_RQl_units`, from
`CutRecordCore.hRQm` and `comp_RQl`), so the units of the slots of a coherent matrix-unit gauge of type Q at the cut
commute with the projectors of the typed `X` taken from the support controls (`cutQ_hXslot`), and the tags of the
gauge are functions of the cores (`cutQ_hfam`). The grades of the gauge at the cut (`cutQGrd`) are the grade of the tag
on `A`, the transition of the frame between the labels on the typed `X` and the unit on a line (`cutQGrd_A`,
`cutQGrd_X`, `cutQGrd_line`).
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
open scoped Matrix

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

open scoped Notation.PRo Notation.PσL SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PL_q Notation.HS

/-- The blocks of the neutral algebra at the cut are not empty: the blocks of a tag of `A`. -/
theorem cutQ_blk_nonempty : Nonempty I.Blk := ⟨(I.blkOf (I.tagIx (compiledLetterIdx Lf.period .even) 0)).1⟩

attribute [local instance] cutQ_blk_nonempty

/-- **The components of the support control of a typed `X` commute with the units of its letter** (`CutRecordCore.hRQm`
and `comp_RQl`): the left units at `false`, the right units at `true`. -/
theorem cutQ_RQl_units (side o : Bool) (v : Fin I.D) (i : I.Blk) (r s : Fin I.B) (b c : I.J₀) :
    cond side I.mR I.mL (PL ((PRo).letter (.odd o))) i r s b c *
        codeCompOf I.C ⟨I.toCutPalData.RQl ((PRo).letter (.odd o)), (RQl_rRealB I.toCutPalData _).mem⟩ b c (I.e v) =
      codeCompOf I.C ⟨I.toCutPalData.RQl ((PRo).letter (.odd o)), (RQl_rRealB I.toCutPalData _).mem⟩ b c (I.e v) *
        cond side I.mR I.mL (PL ((PRo).letter (.odd o))) i r s b c := by
  have e : codeCompOf I.C ⟨I.toCutPalData.RQl ((PRo).letter (.odd o)), (RQl_rRealB I.toCutPalData _).mem⟩ b c
      (I.e v) = (I.rqScale ((PRo).letter (.odd o)))⁻¹ • codeCompOf I.C
        ⟨I.RQ ((PRo).letter (.odd o)), I.toCutPalData.RQ_memB _⟩ b c (I.e v) :=
    I.comp_RQl _ b c (I.e v)
  have h := I.hRQm (.odd o) (Or.inr ⟨o, rfl⟩) v i r s b c
  rw [e]
  cases side
  · have h1 : I.mL (PL ((PRo).letter (.odd o))) i r s b c *
        codeCompOf I.C ⟨I.RQ ((PRo).letter (.odd o)), I.toCutPalData.RQ_memB _⟩ b c (I.e v) =
        codeCompOf I.C ⟨I.RQ ((PRo).letter (.odd o)), I.toCutPalData.RQ_memB _⟩ b c (I.e v) *
          I.mL (PL ((PRo).letter (.odd o))) i r s b c := h.1.symm
    show I.mL (PL ((PRo).letter (.odd o))) i r s b c * (_ • _) = (_ • _) * I.mL (PL ((PRo).letter (.odd o))) i r s b c
    rw [Matrix.mul_smul, h1, Matrix.smul_mul]
  · have h2 : I.mR (PL ((PRo).letter (.odd o))) i r s b c *
        codeCompOf I.C ⟨I.RQ ((PRo).letter (.odd o)), I.toCutPalData.RQ_memB _⟩ b c (I.e v) =
        codeCompOf I.C ⟨I.RQ ((PRo).letter (.odd o)), I.toCutPalData.RQ_memB _⟩ b c (I.e v) *
          I.mR (PL ((PRo).letter (.odd o))) i r s b c := h.2.symm
    show I.mR (PL ((PRo).letter (.odd o))) i r s b c * (_ • _) = (_ • _) * I.mR (PL ((PRo).letter (.odd o))) i r s b c
    rw [Matrix.mul_smul, h2, Matrix.smul_mul]

variable {K₀ : ℕ}
  {V : ∀ (y : PLetter Lf.period) (l m : I.J₀), Matrix (I.Rg.Idx (.letter y) l m) (I.Rg.Idx (.letter y) l m) ℂ}
  {famA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → I.Gy (cutL .even)}
  {multA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → Fin 2}
  {rowA colA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → Fin I.B}
  {blkX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → I.Blk × I.Blk}
  {rowX colX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Fin I.B}
  {multX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Fin K₀}
  {liveX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Bool}
  {πX : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL (.odd true))) l m ≃ I.Rg.Idx (.letter (cutL (.odd false))) m l}
  {lA GrA : ∀ l m : I.J₀, Matrix (I.Rg.Idx (.letter (cutL .even)) l m) (I.Rg.Idx (.letter (cutL .even)) l m) ℂ}
  {lX rX GrX : ∀ (b : Bool) (l m : I.J₀), Matrix (I.Rg.Idx (.letter (cutL (.odd b))) l m)
    (I.Rg.Idx (.letter (cutL (.odd b))) l m) ℂ} {Mq : QMultCoords K₀}
  (hQ : CutGaugeQ PRo I.Pp PσL (cutLB T R) I.mL I.mR (I.Tf (cutL .even)) (I.ιA (cutL .even)) I.blkOf
    (fun b l m => I.readProjL R (.odd b) l m) V famA multA rowA colA blkX rowX colX multX liveX πX lA GrA lX rX GrX Mq)

open scoped Notation.GG_3 Notation.PΦ_3

set_option hygiene false in
local notation "PtX" => (physPtX T R (cutPalB I.toCutPalData) I.Pp (FibreGauge.ofLetters I.Rg V hQ.unitary) I.C
  I.toCutPalData.RQl (RQl_rRealB I.toCutPalData) I.e)

/-- **The units of the slots commute with the projector of a typed `X` taken from its support control** at the cut
(the hypothesis `hX` of `cutSlotQ_comm_gaugePt`; `cutRow_comm_readerKron`, `cutCol_comm_readerKron`). -/
theorem cutQ_hXslot (bb o : Bool) (v : Fin I.D) (i : I.Blk) (r s : Fin I.B) :
    letterOps (ActsT PRo) (hQ.cutSlotQ HS bb) i r s ((PRo).letter (.odd o)) * PtX ((PRo).letter (.odd o)) v =
      PtX ((PRo).letter (.odd o)) v * letterOps (ActsT PRo) (hQ.cutSlotQ HS bb) i r s ((PRo).letter (.odd o)) := by
  rw [physPtX_eq T R (cutPalB I.toCutPalData) I.Pp GG I.C I.toCutPalData.RQl (RQl_rRealB I.toCutPalData) I.e _
    (isSortT_odd PRo o) v]
  cases bb
  · exact cutRow_comm_readerKron PRo I.Pp GG PσL _ _ _ _ _ _ I.mL (hQ.hex_q HS) hQ.hinj_aq (hQ.hinj_xq HS)
      (hQ.h_lq HS) _ (Or.inr ⟨o, rfl⟩) _ (fun i r s b c => by
        rw [codeCompOf_gauge]
        exact conj_comm_of_comm _ _ _ ((GG).U_unitary _ b c).1 (cutQ_RQl_units I R false o v i r s b c)) i r s
  · exact cutCol_comm_readerKron PRo I.Pp GG PσL _ _ _ _ _ _ I.mR (hQ.hex_q HS) hQ.hinj_aq (hQ.hinj_xq HS)
      (hQ.h_rq HS) _ (Or.inr ⟨o, rfl⟩) _ (fun i r s b c => by
        rw [codeCompOf_gauge]
        exact conj_comm_of_comm _ _ _ ((GG).U_unitary _ b c).1 (cutQ_RQl_units I R true o v i r s b c)) i r s

open Classical in
/-- **The tags of the gauge at the cut are functions of the cores** (the hypothesis `hfam` of `cutSlotQ_comm_gaugePt`):
on `A` the tag of the family `famA`, on the typed `X` the default tag, which does not depend on the coordinate. -/
theorem cutQ_hfam (x : Fin (physTables T R).letters) (hx : ActsT PRo x) (t t' : Fin (pdim PΦ PL x))
    (hc : coreT I.Pp GG PσL
        (mergeAX PRo PσL (fun l m c => some (famA l m c, multA l m c)) (fun _ _ _ _ => none) none)
        (mergeAX PRo PσL (fun l m c => I.blkOf (famA l m c)) blkX (Classical.arbitrary (I.Blk × I.Blk)))
        (mergeAX PRo PσL (fun _ _ _ => Fin.last K₀) (fun b l m c => (multX b l m c).castSucc) (Fin.last K₀)) x t =
      coreT I.Pp GG PσL
        (mergeAX PRo PσL (fun l m c => some (famA l m c, multA l m c)) (fun _ _ _ _ => none) none)
        (mergeAX PRo PσL (fun l m c => I.blkOf (famA l m c)) blkX (Classical.arbitrary (I.Blk × I.Blk)))
        (mergeAX PRo PσL (fun _ _ _ => Fin.last K₀) (fun b l m c => (multX b l m c).castSucc) (Fin.last K₀)) x t') :
    famT I.Pp GG PσL (cutFam PRo PσL famA (cutDflt I)) x t =
      famT I.Pp GG PσL (cutFam PRo PσL famA (cutDflt I)) x t' := by
  have hl := congrArg Prod.fst hc
  have hf := congrArg (fun p => p.2.1) hc
  unfold coreT at hl hf
  simp only at hl hf
  unfold famT
  obtain ⟨⟨⟨l, l'⟩, i⟩, rfl⟩ := (totEquiv PΦ PL x).surjective t
  obtain ⟨⟨⟨a, a'⟩, i'⟩, rfl⟩ := (totEquiv PΦ PL x).surjective t'
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hl hf ⊢
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hl
  obtain h | ⟨b, h⟩ := hx
  · subst h
    simp only [mergeAX_A, Option.some.injEq, Prod.mk.injEq] at hf
    have eA := cutFam_A PRo PσL famA (cutDflt I)
    exact (congrFun (congrFun (congrFun eA l) l') i).trans
      (hf.1.trans (congrFun (congrFun (congrFun eA l) l') i').symm)
  · subst h
    have hne : someL PσL ((PRo).letter (.odd b)) ≠ someL PσL ((PRo).letter .even) := fun h =>
      letter_odd_ne_even PRo b (HS (Option.some.inj h))
    simp only [cutFam, dite_eq_right hne]
    rfl

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
