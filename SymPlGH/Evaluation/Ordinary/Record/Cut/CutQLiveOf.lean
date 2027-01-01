module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQLiveFamily
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The fibre family at the type-Q cut vanishes off the live tuples

See Lemma 17.27.

The components of the controlled projectors are absorbed by the read projections in the gauge (`cut_comp_absorb`), so
the fibre family at the cut vanishes off the tuples of live letters (`cut_hliveQ`): the hypothesis `hlive` of the split
data at the coordinates `cutQCoordsOf` (`cutQ_hlive`).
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

section LiveOf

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

open scoped Notation.PΦ_3 SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PL_q Notation.PSig_2 Notation.PEx

/-- **The fibre family at the type-Q cut vanishes off the live tuples** (the hypothesis `hlive` of the split data). -/
theorem cutQ_hlive (G : NonemptyConnectedPublicGraphInput) (t : Fin (tagCount (PEx G)) → Fin I.D) (a : RefAtom PSig)
    (b c : I.J₀) (j : WordIdx (pdim PΦ PL) ((PSig).output a.1)) (i : WordIdx (pdim PΦ PL) ((PSig).input a.1))
    (h : ¬ AllLive (fullCoords PΦ PL) (cutQCoordsOf I R hQ hlA2 hlX2).live ((PSig).output a.1) j ∨
      ¬ AllLive (fullCoords PΦ PL) (cutQCoordsOf I R hQ hlA2 hlX2).live ((PSig).input a.1) i) :
    physKFam T R (cutPalB I.toCutPalData) I.Pp (FibreGauge.ofLetters I.Rg V hQ.unitary)
      (CodeFibre.gauge I.Pp (FibreGauge.ofLetters I.Rg V hQ.unitary) I.C) (cutOpsB I.toCutPalData) I.hO.gauge
      I.toCutPalData.RQl (RQl_rRealB I.toCutPalData) I.toCutPalData.RQl (RQl_rRealB I.toCutPalData)
      (gRZ T R I.toCutPalData.Z) (gRZ_rRealB I.toCutPalData T R) (rReal_zero_cutPalB I.toCutPalData) I.RQ
      (RQ_rRealB I.toCutPalData) I.e G t a b c j i = 0 :=
  cut_hliveQ I R hQ I.RQ (RQ_rRealB I.toCutPalData)
    (fun x j b c => ⟨(cut_comp_absorb I R hQ x j b c).2, (cut_comp_absorb I R hQ x j b c).1⟩) G t a b c j i h

end LiveOf

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
