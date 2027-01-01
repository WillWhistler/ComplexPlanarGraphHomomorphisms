module

public import SymPlGH.Paper.Section17TensorListTables
public import SymPlGH.Paper.Section17ReaderAdjReader

/-! # The Hermitian labels of the actual record table at every position -/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section17

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary.TypedRecord
open SymPlGH.Evaluation.Ordinary.TypedRecord.Strand SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
open SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Ordinary SymPlGH.Geometry SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs
open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Record
open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity)
open Matrix
open scoped Matrix Kronecker BigOperators

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq
attribute [local instance] CutRecordCore.fJ CutRecordCore.dJ CutRecordCore.fGy CutRecordCore.dGy
attribute [local instance] CutRecordCore.gG CutRecordCore.fG CutRecordCore.dG CutRecordCore.aG
attribute [local instance] CutRecordCore.fBlk CutRecordCore.dBlk CutRecordCore.nB CutRecordCore.nD
variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
set_option hygiene false in
local notation "PL" => (someL (physLetterT T R))
set_option hygiene false in
local notation "KR" => (RingHom.fieldRange R.L.complexEmbedding)
set_option hygiene false in
local notation "QB" => (RQ_rRealB I.toCutPalData)

set_option hygiene false in
local notation "GB" => (gRZ_rRealB I.toCutPalData T R)

set_option hygiene false in
local notation "gΦ" => (PlainPalette.fibre (I.Pp.gauge gg))

set_option hygiene false in
local notation "gMat" =>
  (recMat (PlainPalette.fibre (I.Pp.gauge gg)) (physLetterT T R)
    (couponGen (F := cutPalB I.toCutPalData) (physLetterT T R) (fun c => RoleParity (physRoleOf T R c)) (gRZ T R I.Z)
      fun c h => (GB c h).mem)
    (rootScale I.J₀ (physRoles T R)))

set_option hygiene false in
local notation "gRd" =>
  (fun (x : Fin (physTables T R).letters) (v : Fin I.D) (b c : I.J₀) =>
    codeCompOf (CodeFibre.gauge I.Pp gg I.C) ⟨I.RQ x, (QB x).mem⟩ b c (I.e v))

set_option hygiene false in
local notation "gPG" =>
  (fun (x : Fin (physTables T R).letters) (b c : I.J₀) =>
    (PlainPalette.fibre (I.Pp.gauge gg)).map ⟨I.RP x, I.toCutPalData.RP_memB x⟩ b c)

set_option hygiene false in
local notation "gW" => (tableVec gMat (recTagA (PlainPalette.fibre (I.Pp.gauge gg)) (physLetterT T R) gRd gPG t₀))

variable (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) (I : CutRecordInputs T)
  {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

set_option maxHeartbeats 3000000 in
/-- The complement added to the default label is Hermitian since the read
projection is a sum of the opened reader components. -/
theorem cutPaddedTags_adj (gg : FibreGauge I.Rg) (t₀ : Fin I.D) (h : CutReaderAdj I.toCutRecordCore)
    (x : Fin (physTables T R).letters) (v : Fin I.D) : (vecTag gW x v)ᴴ = vecTag gW x v := by
  have hd : ∀ t (b c : I.J₀), (gRd x t b c)ᴴ = gRd x t b c :=
    fun t b c => cutReaderAdj_gauge I.toCutRecordCore h gg x t b c
  have hp : ∀ b c : I.J₀, (gPG x b c)ᴴ = gPG x b c := by
    intro b c
    have hs : ∑ v, gRd x v b c = gPG x b c :=
      codeCompOf_gauge_sum_map I.Pp gg I.C ⟨I.RP x, I.toCutPalData.RP_memB x⟩ b c ⟨I.RQ x, (QB x).mem⟩ I.e
        (I.hRQsum x b c)
    rw [← hs, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun t _ => hd t b c
  rw [vecTag_tableVec, recTagA, recTag_eq, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_add, hd, Matrix.mul_assoc]
  split_ifs
  · rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hp]
  · rw [Matrix.conjTranspose_zero]

def CutPaddedTags (gg : FibreGauge I.Rg) (t₀ : Fin I.D) : Prop :=
  let w := fun s => R.L.complexEmbedding (R.f (gW s))
  ∀ a, (∑ i, vecTag w a i) = 1 ∧ ∀ i, (vecTag w a i)ᴴ = vecTag w a i

theorem cutPaddedTags (gg : FibreGauge I.Rg) (t₀ : Fin I.D) (h : CutReaderAdj I.toCutRecordCore)
    (ht : ListTablesAtCut T I R gg t₀) : CutPaddedTags T I R gg t₀ := by
  intro a
  exact ⟨ht.1.complete a, fun i => ht.1.hermitian a i (cutPaddedTags_adj T I R gg t₀ h a i)⟩

end SymPlGH.Paper.Section17
