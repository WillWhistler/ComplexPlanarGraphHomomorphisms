module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionInputsAtDatum
public import SymPlGH.Paper.Section17LoopWeightsInputsInline
public import SymPlGH.Paper.Section17LoopWeightsInputsAtDef

/-!
# The inputs at every braided cut fermion from super points, with the weights of the loop at every label

The weights of the loop at every label carried through `cutFermionInputsAtW_of_superPoints` (Lemma 17.24).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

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
open SymPlGH.CopyPartition (SpecialDaggerFrobeniusMatrix)
open PlanarCounting.Statement SymPlGH.GHStatement

variable {q : ℕ} {P : Presentation q}
  (Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y))
  (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
  (frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table))
  {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < Lf.period) (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0) [NeZero Lf.period]

set_option maxHeartbeats 1700000 in
/-- **The inputs at every braided cut fermion at the opening datum, with the weights of the loop at every label** (Section 17): the
braided fermion is the cut of the neutral fermion label (`orbitLabelCut_eq_completedCut`), the neutral sector has
super points at the cut (`exists_stateCutSuperPoints`), at which the inputs exist. -/
theorem cutFermionInputsAtW_of_superPoints (hstd : CutFermionCupStandardAt Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (hQM : CutFermionSuperInputsAtW Lf hdiag scale frt hr₀ hrh₀ hW₀) :
    CutFermionInputsAtW Lf hdiag scale frt hr₀ hrh₀ hW₀ := by
  kernel_exact cutFermionInputsAtW_inline Lf hdiag scale frt hr₀ hrh₀ hW₀ hstd hQM

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
