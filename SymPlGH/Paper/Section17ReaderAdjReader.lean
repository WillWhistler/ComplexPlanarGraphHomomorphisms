module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutCoreTransfer

/-! # Reader adjoints at the cut -/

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

variable {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀}

/-- Each component of the controlled reader at every pair of outer labels
is Hermitian. On odd letters these are the compressed operators. -/
def CutReaderAdj (I : CutRecordCore T) : Prop :=
  ∀ x (v : Fin I.D) (l m : I.J₀),
    (codeCompOf I.C ⟨I.RQ x, I.toCutPalData.RQ_memB x⟩ l m (I.e v))ᴴ =
      codeCompOf I.C ⟨I.RQ x, I.toCutPalData.RQ_memB x⟩ l m (I.e v)

/-- Every change of fibre coordinates preserves the reader adjoints. -/
theorem cutReaderAdj_gauge (I : CutRecordCore T) (h : CutReaderAdj I) (gg : FibreGauge I.Rg) :
    ∀ x (v : Fin I.D) (l m : I.J₀),
      (codeCompOf (CodeFibre.gauge I.Pp gg I.C) ⟨I.RQ x, I.toCutPalData.RQ_memB x⟩ l m (I.e v))ᴴ =
        codeCompOf (CodeFibre.gauge I.Pp gg I.C) ⟨I.RQ x, I.toCutPalData.RQ_memB x⟩ l m (I.e v) := by
  intro x v l m
  rw [codeCompOf_gauge, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_mul, h x v l m, Matrix.mul_assoc]

theorem cutReaderAdj_wordGauge (I : CutRecordCore T) (h : CutReaderAdj I) : CutReaderAdj (cutGauged I) :=
  cutReaderAdj_gauge I h I.Rg.wordGauge

end SymPlGH.Paper.Section17
