module

public import SymPlGH.Paper.Section17TensorListField

/-! # Lemma 17.29 at a cut: the adjoint, both closures and the label laws. -/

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

variable {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀} {I : CutRecordInputs T}
  {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
  {V : ∀ (y : PLetter Lf.period) (l m : I.J₀), Matrix (I.Rg.Idx (.letter y) l m) (I.Rg.Idx (.letter y) l m) ℂ}

set_option hygiene false in
local notation "K₀" => RingHom.fieldRange R.L.complexEmbedding

/-- Section into the one record field followed by its complex embedding. -/
def recordArray {Y Z : Type} (A : Matrix Y Z ℂ) : Matrix Y Z ℂ :=
  (A.map R.f).map R.L.complexEmbedding

theorem recordArray_alg {Y Z : Type} (A : Matrix Y Z ℂ) (y : Y) (z : Z) :
    IsAlgebraic ℚ (recordArray R A y z) :=
  isAlgebraic_complexEmbedding_record R.L _

variable {R}

theorem CutTensorField.array (h : CutTensorField T I R V) {Y Z : Type} {A : Matrix Y Z ℂ}
    (hA : EntriesIn K₀ A) : recordArray R A = A :=
  Matrix.ext fun i j => h.entries.hRf _ (hA i j)

theorem CutTensorField.adjoint (h : CutTensorField T I R V) {Y Z : Type} {A : Matrix Y Z ℂ}
    (hA : EntriesIn K₀ A) : recordArray R Aᴴ = (recordArray R A)ᴴ := by
  rw [h.array hA]
  exact h.array (fun i j => PhysRecordField.star_mem_range R (hA j i))

/-- The closures of any operator by the two legs of a cup block. -/
def RecordCupTraces {Y Z : Type} [Fintype Y] [Fintype Z] (A : Matrix Y Z ℂ) (B : Matrix Z Y ℂ) : Prop :=
  B = Aᴴ ∧ (∀ E : Matrix Y Y ℂ, (B * E * A).trace = E.trace) ∧
    (∀ E : Matrix Z Z ℂ, (A * E * B).trace = E.trace)

private theorem recordCupTraces_of_unitary {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    (A : Matrix Y Z ℂ) (hu : Aᴴ * A = 1 ∧ A * Aᴴ = 1) : RecordCupTraces A Aᴴ := by
  refine ⟨rfl, fun E => ?_, fun E => ?_⟩
  · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hu.2, Matrix.one_mul]
  · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hu.1, Matrix.one_mul]

set_option maxHeartbeats 2000000 in
/-- Actual arrays of the label operators, the opened readers, the generators and the cups.
The opened reader acts on the image of its support projection. -/
structure CutArrayLaws (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) (I : CutRecordInputs T)
    {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) : Prop where
  labels : ∀ (y : PLetter Lf.period) (l m : I.J₀),
    (∑ g, recordArray R (I.Tf y g l m)) = 1 ∧
      ∀ g, (recordArray R (I.Tf y g l m))ᴴ = recordArray R (I.Tf y g l m)
  reader : ∀ x (l m : I.J₀),
    let A := fun v => recordArray R (codeCompOf I.C ⟨I.RQ x, I.toCutPalData.RQ_memB _⟩ l m (I.e v))
    let B := recordArray R (I.Rg.map ⟨I.RP x, I.toCutPalData.RP_memB x⟩ l m)
    (∑ v, A v) = B ∧ B * B = B ∧ ∀ v, A v * B = A v ∧ B * A v = A v
  generator : ∀ c h (l m : I.J₀),
    let G := gRZ T R I.Z c h
    let hg := (gRZ_rRealB I.toCutPalData T R c h).mem
    recordArray R (I.Rg.map ⟨G, hg⟩ l m) = I.Rg.map ⟨G, hg⟩ l m ∧
      recordArray R (I.Rg.map ⟨Gᴴ, (cutPalB I.toCutPalData).adjoint_mem hg⟩ l m) =
        (recordArray R (I.Rg.map ⟨G, hg⟩ l m))ᴴ
  closures : ∀ (x : CompiledLetter Lf.period) (l m : I.J₀), RecordCupTraces
    (recordArray R (cupKB (physRoles T R) I.Pp.fibre (physLetterT T R) (cutLB T R) x l m))
    (recordArray R (capKB (physRoles T R) I.Pp.fibre (physLetterT T R) (cutLB T R) x m l))

set_option maxHeartbeats 5000000 in
theorem CutTensorField.laws (h : CutTensorField T I R V) : CutArrayLaws T I R := by
  constructor
  · intro y l m
    have eq := fun g => h.array (h.tag y g l m)
    simp only [eq]
    exact ⟨I.TF.sum _ _ _, fun g => I.TF.adjoint _ g _ _⟩
  · intro x l m
    have eq : ∀ v, recordArray R (codeCompOf I.C ⟨I.RQ x, I.toCutPalData.RQ_memB _⟩ l m (I.e v)) =
        codeCompOf I.C ⟨I.RQ x, I.toCutPalData.RQ_memB _⟩ l m (I.e v) :=
      fun v => h.array (h.entries.hQK x l m v)
    simp only [eq, h.array (h.entries.hPK x l m)]
    exact ⟨I.hRQsum x l m, I.hRPidem x l m, fun v => I.hRQP x v l m⟩
  · intro c hc l m
    refine ⟨h.array (h.entries.hGK c hc l m), ?_⟩
    rw [I.Rg.map_adjoint ⟨gRZ T R I.Z c hc, (gRZ_rRealB I.toCutPalData T R c hc).mem⟩ l m]
    exact h.adjoint (h.entries.hGK c hc l m)
  · intro x l m
    rw [I.hC2 R x l m, h.adjoint (h.cup x l m), h.array (h.cup x l m)]
    exact recordCupTraces_of_unitary _ (cupKB_unitary_of_cupStandard (physRoles T R) I.Pp (cutLB T R)
      x (I.hcupStd x) l m)

end SymPlGH.Paper.Section17
