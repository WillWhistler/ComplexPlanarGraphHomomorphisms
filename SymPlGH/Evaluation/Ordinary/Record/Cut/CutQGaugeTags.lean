module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQCoordsGauge
public import SymPlGH.Evaluation.Ordinary.Record.PhysGaugeTags
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QGaugeTags
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The reader projectors at the cut in a coherent matrix-unit gauge of type Q

See Lemma 17.27.

At multiplicity two the tags of `A` have multiplicity twice the square of the size of the blocks (`cut_hmaq`), so a
coherent matrix-unit gauge of type Q of the inputs at the cut gives gauge data of the tags (`cutGaugeTagsQ`), and the
reader projectors of the support controls in the gauge are the projectors of the tags of the gauge (`cutPhysPjQ`).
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

open scoped Notation.PRo Notation.PσL

/-- The default tag of a coordinate of a letter at the cut. -/
def cutDflt : ∀ y (l l' : I.J₀), I.Rg.Idx (.letter y) l l' → I.Gy y := fun y l l' i =>
  Classical.choice (nonempty_tag I.Tf I.grOf (· = cutL .even) I.TF y l l' i)

/-- **At multiplicity two the tags of `A` have multiplicity twice the square of the size of the blocks.** -/
theorem cut_hmaq (hμ : I.μ = 2) : I.M (cutL .even) = I.B * I.B * 2 := by rw [I.hMA, hμ]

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

/-- **A coherent matrix-unit gauge of type Q at the cut gives gauge data of the tags** (Lemma 17.27). -/
theorem cutGaugeTagsQ (hμ : I.μ = 2)
    (hQ : CutGaugeQ PRo I.Pp PσL (cutLB T R) I.mL I.mR (I.Tf (cutL .even)) (I.ιA (cutL .even)) I.blkOf
      (fun b l m => I.readProjL R (.odd b) l m) V famA multA rowA colA blkX rowX colX multX liveX πX lA GrA lX rX GrX
      Mq) :
    GaugeTags PRo I.tagTr I.lineR cutTrXL I.Pp (FibreGauge.ofLetters I.Rg V hQ.unitary) PσL I.Tf I.grOf
      (· = cutL .even) (cutFam PRo PσL famA (cutDflt I)) (multMUQ PRo PσL (cut_hmaq I hμ) I.hM rowA colA multA)
      I.tagIx :=
  gaugeTagsQ (ρ := PRo) (tagTr := I.tagTr) (lineR := I.lineR) (trXL := cutTrXL) (P := I.Pp) (σ' := PσL)
    (LB := cutLB T R) (Tf := I.Tf) (grOf := I.grOf) (tagged := (· = cutL .even)) (tagIx := I.tagIx) (ML := I.mL)
    (MR := I.mR) (ιg := I.ιA (cutL .even)) (blkOf := I.blkOf)
    (PX := fun b l m => I.readProjL R (.odd b) l m) (V := V) (famA := famA) (multA := multA)
    (rowA := rowA) (colA := colA) (blkX := blkX) (rowX := rowX) (colX := colX) (multX := multX) (liveX := liveX)
    (πX := πX) (lA := lA) (GrA := GrA) (lX := lX) (rX := rX) (GrX := GrX) (Mq := Mq) (dflt := cutDflt I)
    I.TF (cut_hmaq I hμ) I.hone I.hsub I.hM hQ
    (fun x hx hX => by
      rcases physSort_cases T R x hx with rfl | ⟨o, rfl⟩
      · rfl
      · exact absurd rfl (hX o))
    (fun x v hx hX => by
      rcases physSort_cases T R x hx with rfl | ⟨o, rfl⟩
      · exact I.htagGrade v
      · exact absurd rfl (hX o))
    (fun b l l' i => cutTrXL_smul b (I.hxShift b l l' i)) I.hlines

/-- On the sort letters other than a typed `X` the components of the support controls are the tags. -/
theorem cut_hRQAl (x : Fin (physTables T R).letters) (v : Fin I.D) (b c : I.J₀) (hx : IsSortT PRo x)
    (hX : ∀ o, (PRo).letter (.odd o) ≠ x) :
    codeCompOf I.C ⟨I.toCutPalData.RQl x, (RQl_rRealB I.toCutPalData x).mem⟩ b c (I.e v) =
      I.Tf (someL PσL x) (I.tagIx x v) b c := by
  rcases physSort_cases T R x hx with rfl | ⟨o, rfl⟩
  · exact I.h_rq_al v b c
  · exact absurd rfl (hX o)

/-- **The reader projectors at the cut in a coherent matrix-unit gauge of type Q are the projectors of the tags of
the gauge** (Lemma 17.27; the hypothesis `hPj`). -/
theorem cutPhysPjQ (hμ : I.μ = 2)
    (hQ : CutGaugeQ PRo I.Pp PσL (cutLB T R) I.mL I.mR (I.Tf (cutL .even)) (I.ιA (cutL .even)) I.blkOf
      (fun b l m => I.readProjL R (.odd b) l m) V famA multA rowA colA blkX rowX colX multX liveX πX lA GrA lX rX GrX
      Mq) {k : ℕ} (z : Fin k → Fin I.D) :
    physPj T R (cutPalB I.toCutPalData) (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hQ.unitary)).fibre
        (CodeFibre.gauge I.Pp (FibreGauge.ofLetters I.Rg V hQ.unitary) I.C) I.toCutPalData.RQl
        (RQl_rRealB I.toCutPalData) I.e z =
      ptAt (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hQ.unitary)).fibre (someL PσL)
        (gaugePt PRo I.Pp (FibreGauge.ofLetters I.Rg V hQ.unitary) PσL (cutFam PRo PσL famA (cutDflt I)) I.tagIx
          (physPtX T R (cutPalB I.toCutPalData) I.Pp (FibreGauge.ofLetters I.Rg V hQ.unitary) I.C
            I.toCutPalData.RQl (RQl_rRealB I.toCutPalData) I.e))
        (List.ofFn z) :=
  physPj_gauge T R (cutPalB I.toCutPalData) I.Pp (FibreGauge.ofLetters I.Rg V hQ.unitary) I.C I.toCutPalData.RQl
    (RQl_rRealB I.toCutPalData) I.e I.tagTr I.lineR cutTrXL I.Tf I.grOf (· = cutL .even)
    (cutFam PRo PσL famA (cutDflt I)) (multMUQ PRo PσL (cut_hmaq I hμ) I.hM rowA colA multA) I.tagIx
    (cutGaugeTagsQ I R hμ hQ) (cut_hRQAl I R) z

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
