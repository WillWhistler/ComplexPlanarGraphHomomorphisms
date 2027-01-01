module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionBranchesInline
public import SymPlGH.Util.KernelRefl

/-!
# The case that is not plain at the opening datum

See Lemmas 17.27 and 17.16. Outside the plain case a neutral
fermion label exists, its image at the cut is a braided fermion (`CutFermionBraidedAt`), at which the record tags carry
inputs at the cut (`CutFermionInputsAt`); together they give the case that is not plain (`cutBranchesAt_of_fermion`,
from `cutBranchesAt_of_fermion_inline`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Symmetric.CodeOpeningData SymPlGH.ComplexDagger
open SymPlGH.CompactOpening SymPlGH.IdempotentCompletion SymPlGH.Tensor.Opening SymPlGH.Evaluation.Frames
open SymPlGH.NeutralReconstruction
open SymPlGH.Evaluation.Ordinary.Palette (PLetter statePalette stateCutReading statePaletteReading
  statePaletteReading_unitDetects statePalettePoints stateNeutralι stateNeutralEven stateNeutralObj
  stateNeutralEvenMul stateNeutralEvenUnit stateDatum tagGrade tagGrade_bijective LineExtra lineExtraMat
  LineCodePasses liftFamilyInput)
open OrderedCoordinateMatrix Matrix SymPlGH.Algebra.SuperStar FinSuperStarAlgebra
open PlanarCounting.Statement SymPlGH.GHStatement

variable {q : ℕ} {P : Presentation q}
  (Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y))
  (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
  (frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table))
  {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < Lf.period) (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0) [NeZero Lf.period]

set_option maxHeartbeats 1700000 in
/-- **The case that is not plain at the opening datum** (Lemmas 17.16 and 17.27): outside the plain
case a neutral fermion label exists (`exists_neutralFermion_of_not_plain`), its image at the cut is a braided fermion,
at which the record tags carry inputs at the cut. -/
theorem cutBranchesAt_of_fermion (hB : CutFermionBraidedAt Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (hF : CutFermionInputsAt Lf hdiag scale frt hr₀ hrh₀ hW₀) : CutBranchesAt Lf hdiag scale frt hr₀ hrh₀ hW₀ := by
  kernel_exact cutBranchesAt_of_fermion_inline Lf hdiag scale frt hr₀ hrh₀ hW₀ hB hF

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
