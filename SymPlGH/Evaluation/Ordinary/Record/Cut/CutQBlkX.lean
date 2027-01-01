module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQGaugeTags
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QGaugeShift
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CfgBlkTags
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutPaletteB
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQSplitPhase
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QGaugeSlots
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The blocks of the tags of a typed `X` at the type-Q cut

See Lemma 17.27.

In a coherent matrix-unit gauge of type Q the projector of a tag on a typed `X` is the projector of the support
control of the record at the tag, whose components lie under the block units of the centre choices of the point
(`CutRecordCore.h_rq_xblkl`) and commute with the units (`CutRecordCore.h_r_qml`), the units of the letter multiplying as
matrix units (`hmActX`). So every coordinate in the support of the projector of a tag of a typed `X` carries the block
pair of the tag (`cutQ_hblkX`, through `cfgBlk_of_tags`): the hypothesis `hblkX` of the gates through implementers.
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

section TagBlocks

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


/-- **The coordinates of a typed `X` in the support of the projector of a tag at the type-Q cut carry the block pair of
the tag** (the hypothesis `hblkX` of the gates through implementers, with `blkXv := I.blkXv`). -/
theorem cutQ_hblkX [Nonempty I.Blk] (o : Bool) (v : Fin I.D) (s : Fin (pdim PΦ PL ((PRo).letter (.odd o))))
    (hs : InSupp (gaugePt PRo I.Pp GG PσL (cutFam PRo PσL famA (cutDflt I)) I.tagIx (PX) ((PRo).letter (.odd o)) v)
      s) :
    (coreT I.Pp GG PσL (mergeAX PRo PσL (fun l m c => some (famA l m c, multA l m c)) (fun _ _ _ _ => none) none)
      (mergeAX PRo PσL (fun l m c => I.blkOf (famA l m c)) blkX (Classical.arbitrary (I.Blk × I.Blk)))
      (mergeAX PRo PσL (fun _ _ _ => Fin.last _) (fun b l m c => (multX b l m c).castSucc) (Fin.last _)) _ s).2.2.1 =
      I.blkXv o v := by
  have hσ : Function.Injective PσL := (compiledLetterIdx Lf.period).symm.injective
  have hs' : InSupp ((PX) ((PRo).letter (.odd o)) v) s := by
    unfold gaugePt at hs
    rwa [letterOf_letter] at hs
  exact (cfgBlk_of_tags (T := T) (R := R) (F := cutPalB I.toCutPalData) (Pp := I.Pp) (gg := GG) (C₀ := I.C)
    (RQℓ := I.toCutPalData.RQl) (hRQℓ := RQl_rRealB I.toCutPalData) (e := I.e) (ML := I.mL) (MR := I.mR)
    (hL := hQ.h_lq hσ) (hR := hQ.h_rq hσ)
    (blkXv := I.blkXv) (hmulL := fun o => (I.hmActX o).mulL) (hmulR := fun o => (I.hmActX o).mulR)
    (hcomm := fun o => (I.hmActX o).commLR) (hblk := I.h_rq_xblkl)
    (hQL := fun o v i r s b c => (I.h_r_qml (.odd o) (Or.inr ⟨o, rfl⟩) v i r s b c).1.symm)
    (hQR := fun o v i r s b c => (I.h_r_qml (.odd o) (Or.inr ⟨o, rfl⟩) v i r s b c).2.symm) (o := o) (v := v) (s := s) (hs := hs')).2

end TagBlocks

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
